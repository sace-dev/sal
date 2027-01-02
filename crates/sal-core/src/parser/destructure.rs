//! Record destructuring moves: `let Outer(inner: Inner(t), n: count) = take o`.
//!
//! The pattern expands into a private move binding of the whole record (`$takeN: Outer = o`)
//! followed by ordinary field projections (`count = $takeN.n`). A nested pattern (P2-17c)
//! projects its field into its own private move binding (`$takeM: Inner = $takeN.inner`) and
//! expands right after it, so a nested `must` record is consumed exactly like the two-step
//! `let Outer(inner, n) = take o` + `let Inner(t) = take inner`. Private names are numbered in
//! source order, so reformatting never renames them, and no SAL program can spell them.

use super::{ParseError, Parser};
use crate::ast::{Expr, Pattern, Span, Stmt, TypeExpr};
use crate::lexer::TokenKind;

impl Parser {
    /// `Record(` or `ns::Record(` starting at `offset` tokens ahead.
    pub(super) fn at_record_pattern_at(&self, offset: usize) -> bool {
        let kind = |i: usize| self.tokens.get(self.pos + i).map(|t| &t.kind);
        if !matches!(kind(offset), Some(TokenKind::Ident(_))) {
            return false;
        }
        let mut i = offset + 1;
        while matches!(kind(i), Some(TokenKind::ColonColon)) && matches!(kind(i + 1), Some(TokenKind::Ident(_))) {
            i += 2;
        }
        matches!(kind(i), Some(TokenKind::LParen))
    }

    /// `let Record(`, `let ns::Record(`, `var Record(`, or `var ns::Record(` starts a record destructuring.
    pub(super) fn at_destructuring_take(&self) -> bool {
        let is_let_or_var = matches!(self.peek_kind(), TokenKind::Let)
            || matches!(self.peek_kind(), TokenKind::Ident(w) if w == "var");
        is_let_or_var && self.at_record_pattern_at(1)
    }

    /// `var <ident>` inside a pattern: marks a binding (or nested record pattern) mutable.
    /// Leaves `var` usable as an ordinary field/binding name before `,`, `)`, or `:`.
    fn at_var_modifier(&self) -> bool {
        matches!(self.peek_kind(), TokenKind::Ident(w) if w == "var")
            && matches!(self.tokens.get(self.pos + 1).map(|t| &t.kind), Some(TokenKind::Ident(_)))
    }

    /// The next private destructuring name (`$take0`, `$ignore1`, ...) in source order.
    fn private_name(&mut self, prefix: &str) -> String {
        self.destructures += 1;
        format!("{prefix}{}", self.destructures - 1)
    }

    /// `Ident(` or `Ident::Ident(` ahead: a nested record pattern in a field binding.
    fn at_nested_pattern(&self) -> bool {
        self.at_record_pattern_at(0)
    }

    /// `Record(field, var field, field: var name, var field:, field: Nested(..), _)` for the move
    /// binding `temp`: returns the record type and its projections (each nested pattern's expansion
    /// follows its own field).
    // @sace-calls private_name
    // @sace-calls qualified_tail
    // @sace-calls at_nested_pattern
    // @sace-calls at_var_modifier
    fn parse_record_pattern(&mut self, temp: &str, default_mutable: bool, span: Span) -> Result<(TypeExpr, Vec<Stmt>), ParseError> {
        self.enter_depth()?;
        let (record, _) = self.expect_ident("record name")?;
        let record = self.qualified_tail(record)?;
        self.consume(&TokenKind::LParen, "`(`")?;
        let mut fields = Vec::new();
        self.skip_newlines();
        while !matches!(self.peek_kind(), TokenKind::RParen) {
            let has_item_var = self.at_var_modifier();
            if has_item_var {
                self.advance();
            }
            let item_mutable = default_mutable || has_item_var;
            if self.at_nested_pattern() {
                let inner = self.private_name("$take");
                let value = Expr::FieldAccess { base: Box::new(Expr::Var(temp.to_owned(), span)), field: format!("${}", fields.len()), span };
                let (ty, projections) = self.parse_record_pattern(&inner, item_mutable, span)?;
                fields.push(Stmt::Let { mutable: false, is_take: false, name: inner, ty: Some(ty), value, span });
                fields.extend(projections);
            } else {
                let (field, field_span) = self.expect_ident("record field")?;
                if has_item_var && field == "_" {
                    self.exit_depth();
                    return Err(ParseError {
                        line: field_span.line,
                        col: field_span.col,
                        message: "cannot bind wildcard `_` with `var`".to_string(),
                    });
                }
                let value = Expr::FieldAccess { base: Box::new(Expr::Var(temp.to_owned(), span)), field: field.clone(), span };
                let bound = matches!(self.peek_kind(), TokenKind::Colon);
                if bound {
                    self.advance();
                    self.skip_newlines();
                }
                if bound && matches!(self.peek_kind(), TokenKind::Comma | TokenKind::RParen) {
                    let (name, mutable) = if field == "_" {
                        (self.private_name("$ignore"), false)
                    } else {
                        (field, item_mutable)
                    };
                    fields.push(Stmt::Let { mutable, is_take: false, name, ty: None, value, span });
                } else if bound {
                    let has_binding_var = self.at_var_modifier();
                    if has_binding_var {
                        self.advance();
                    }
                    let binding_mutable = item_mutable || has_binding_var;
                    if self.at_nested_pattern() {
                        let inner = self.private_name("$take");
                        let (ty, projections) = self.parse_record_pattern(&inner, binding_mutable, span)?;
                        fields.push(Stmt::Let { mutable: false, is_take: false, name: inner, ty: Some(ty), value, span });
                        fields.extend(projections);
                    } else {
                        let (binding, binding_span) = self.expect_ident("field binding")?;
                        if has_binding_var && binding == "_" {
                            self.exit_depth();
                            return Err(ParseError {
                                line: binding_span.line,
                                col: binding_span.col,
                                message: "cannot bind wildcard `_` with `var`".to_string(),
                            });
                        }
                        let (name, mutable) = if binding == "_" {
                            (self.private_name("$ignore"), false)
                        } else {
                            (binding, binding_mutable)
                        };
                        fields.push(Stmt::Let { mutable, is_take: false, name, ty: None, value, span });
                    }
                } else {
                    let (name, mutable) = if field == "_" {
                        (self.private_name("$ignore"), false)
                    } else {
                        (field, item_mutable)
                    };
                    fields.push(Stmt::Let { mutable, is_take: false, name, ty: None, value, span });
                }
            }
            self.skip_newlines();
            if !matches!(self.peek_kind(), TokenKind::Comma) { break; }
            self.advance();
            self.skip_newlines();
        }
        self.consume(&TokenKind::RParen, "`)`")?;
        self.exit_depth();
        Ok((TypeExpr::named(record), fields))
    }

    /// Expand `let Record(..) = [take] source` or `var Record(..) = [take] source` into a private
    /// move binding and its projections.
    // @sace-calls private_name
    // @sace-calls parse_record_pattern
    pub(super) fn parse_destructuring_take(&mut self, stmts: &mut Vec<Stmt>) -> Result<(), ParseError> {
        let tok = self.advance();
        let default_mutable = matches!(&tok.kind, TokenKind::Ident(w) if w == "var");
        let span = tok.span;
        let temp = self.private_name("$take");
        let (record, fields) = self.parse_record_pattern(&temp, default_mutable, span)?;
        self.consume(&TokenKind::Eq, "`=`")?;
        let is_take = if matches!(self.peek_kind(), TokenKind::Take) {
            self.advance();
            true
        } else {
            false
        };
        let value = if is_take {
            let (source, at) = self.expect_ident("record variable")?;
            if matches!(self.peek_kind(), TokenKind::Dot) {
                return self.err(format!(
                    "cannot `take` a field path of `{source}`: a destructuring move takes a whole variable; \
                     destructure `{source}` itself with a nested pattern, e.g. `let Outer(inner: Inner(..), ..) = take {source}`"
                ));
            }
            Expr::Var(source, at)
        } else {
            self.parse_expr()?
        };
        stmts.push(Stmt::Let { mutable: false, is_take, name: temp, ty: Some(record), value, span });
        stmts.extend(fields);
        Ok(())
    }

    fn parse_pattern_i128(&mut self) -> Result<i128, ParseError> {
        match self.peek_kind().clone() {
            TokenKind::Int(n) => {
                let sp = self.advance().span;
                self.u128_to_i128(n, sp)
            }
            TokenKind::Minus => {
                let sp = self.advance().span;
                match self.peek_kind().clone() {
                    TokenKind::Int(n) => {
                        self.advance();
                        self.neg_u128_to_i128(n, sp)
                    }
                    other => self.err(format!("expected integer literal after `-` in pattern, found {other}")),
                }
            }
            other => self.err(format!("expected integer bound in range pattern, found {other}")),
        }
    }

    // @sace-calls qualified_tail
    // @sace-calls parse_pattern_i128
    // @sace-calls at_var_modifier
    fn parse_pattern_atom(&mut self) -> Result<Pattern, ParseError> {
        if self.at_var_modifier() {
            return self.err("`var` pattern bindings are only supported in `let`/`var` record destructuring");
        }
        match self.peek_kind().clone() {
            TokenKind::Ident(s) if s == "_" => {
                self.advance();
                Ok(Pattern::Wildcard)
            }
            TokenKind::Ident(name) => {
                self.advance();
                let name = self.qualified_tail(name)?;
                if matches!(self.peek_kind(), TokenKind::LParen) {
                    self.advance();
                    let mut items: Vec<(Option<String>, Pattern)> = Vec::new();
                    let mut has_named = false;
                    self.skip_newlines();
                    if !matches!(self.peek_kind(), TokenKind::RParen) {
                        loop {
                            let is_named_field = matches!(self.peek_kind(), TokenKind::Ident(f) if f != "_")
                                && self.tokens.get(self.pos + 1).is_some_and(|t| t.kind == TokenKind::Colon);
                            if is_named_field {
                                let (field, _) = self.expect_ident("field name")?;
                                self.advance(); // `:`
                                self.skip_newlines();
                                let sub = if matches!(self.peek_kind(), TokenKind::Comma | TokenKind::RParen) {
                                    Pattern::Binding(field.clone())
                                } else {
                                    self.parse_pattern()?
                                };
                                has_named = true;
                                items.push((Some(field), sub));
                            } else {
                                items.push((None, self.parse_pattern()?));
                            }
                            self.skip_newlines();
                            if matches!(self.peek_kind(), TokenKind::Comma) {
                                self.advance();
                                self.skip_newlines();
                                if matches!(self.peek_kind(), TokenKind::RParen) {
                                    break;
                                }
                            } else {
                                break;
                            }
                        }
                    }
                    self.consume(&TokenKind::RParen, "`)`")?;
                    if has_named {
                        let mut fields = Vec::with_capacity(items.len());
                        for (field, pat) in items {
                            match (field, pat) {
                                (Some(f), p) => fields.push((f, p)),
                                (None, Pattern::Binding(f)) => fields.push((f.clone(), Pattern::Binding(f))),
                                (None, _) => {
                                    return self.err("cannot mix positional and named fields in record pattern");
                                }
                            }
                        }
                        Ok(Pattern::Record { name, fields })
                    } else {
                        let patterns = items.into_iter().map(|(_, p)| p).collect();
                        Ok(Pattern::Variant { name, patterns })
                    }
                } else if name.contains("::") || name.chars().next().is_some_and(|c| c.is_ascii_uppercase()) {
                    Ok(Pattern::Variant { name, patterns: Vec::new() })
                } else {
                    Ok(Pattern::Binding(name))
                }
            }
            TokenKind::Int(n) => {
                let sp = self.advance().span;
                if matches!(self.peek_kind(), TokenKind::DotDot | TokenKind::DotDotEq) {
                    let inclusive = *self.peek_kind() == TokenKind::DotDotEq;
                    self.advance();
                    let start = self.u128_to_i128(n, sp)?;
                    let end = self.parse_pattern_i128()?;
                    Ok(Pattern::Range { start, end, inclusive })
                } else {
                    Ok(i128::try_from(n).map_or(Pattern::UInt128(n), Pattern::Int))
                }
            }
            TokenKind::Minus => {
                let sp = self.advance().span;
                match self.peek_kind().clone() {
                    TokenKind::Int(n) => {
                        self.advance();
                        let start = self.neg_u128_to_i128(n, sp)?;
                        if matches!(self.peek_kind(), TokenKind::DotDot | TokenKind::DotDotEq) {
                            let inclusive = *self.peek_kind() == TokenKind::DotDotEq;
                            self.advance();
                            let end = self.parse_pattern_i128()?;
                            Ok(Pattern::Range { start, end, inclusive })
                        } else {
                            Ok(Pattern::Int(start))
                        }
                    }
                    other => self.err(format!("expected integer literal after `-` in pattern, found {other}")),
                }
            }
            TokenKind::True => {
                self.advance();
                Ok(Pattern::Bool(true))
            }
            TokenKind::False => {
                self.advance();
                Ok(Pattern::Bool(false))
            }
            TokenKind::Str(s) => {
                self.advance();
                Ok(Pattern::Str(s))
            }
            other => self.err(format!("expected match pattern, found {other}")),
        }
    }

    /// Parses a match / `if let` pattern including or-patterns (`p1 | p2`), nested choice
    /// variants, string literals, and `..` / `..=` ranges.
    // @sace-calls parse_pattern_atom
    pub(super) fn parse_pattern(&mut self) -> Result<Pattern, ParseError> {
        self.enter_depth()?;
        let first = self.parse_pattern_atom()?;
        if *self.peek_kind() != TokenKind::Pipe {
            self.exit_depth();
            return Ok(first);
        }
        let mut alts = vec![first];
        while *self.peek_kind() == TokenKind::Pipe {
            self.advance();
            alts.push(self.parse_pattern_atom()?);
        }
        self.exit_depth();
        Ok(Pattern::Or(alts))
    }
}
