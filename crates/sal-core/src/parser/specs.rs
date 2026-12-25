use super::{ParseError, Parser};
use crate::ast::{CallArg, Expr, Field, Item, ParamMode, Span, Stmt};
use crate::lexer::TokenKind;

// Spec forms use unspellable intrinsic calls so generic AST visitors (including
// contract hashing and old-snapshot collection) traverse every operand. Only
// the predicate argument is named: its name introduces the range binder.
fn operand(expr: Expr, name: Option<String>) -> CallArg {
    CallArg {
        span: expr.span(),
        mode: ParamMode::Read,
        name,
        expr,
    }
}

impl Parser {
    pub(super) fn parse_quantifier(&mut self, word: &str, span: Span) -> Result<Expr, ParseError> {
        let (var, _) = self.expect_ident("quantifier variable")?;
        self.consume(&TokenKind::Ident("in".into()), "`in`")?;
        let lo = self.parse_expr()?;
        let mut height = self.last_expr_height;
        self.consume(&TokenKind::DotDot, "`..`")?;
        let hi = self.parse_expr()?;
        height = height.max(self.last_expr_height);
        self.consume(&TokenKind::FatArrow, "`=>`")?;
        self.skip_newlines();
        let body = self.parse_expr()?;
        self.last_expr_height = height.max(self.last_expr_height).saturating_add(1);
        self.check_depth(self.depth.saturating_add(self.last_expr_height))?;
        Ok(Expr::Call {
            callee: format!("$spec.{word}"),
            args: vec![
                operand(lo, None),
                operand(hi, None),
                operand(body, Some(var)),
            ],
            type_args: vec![],
            span,
        })
    }

    pub(super) fn parse_loop_body(&mut self, is_while: bool) -> Result<Vec<Stmt>, ParseError> {
        let mut body = Vec::new();
        self.skip_newlines();
        while let TokenKind::Ident(word) = self.peek_kind().clone() {
            if !matches!(word.as_str(), "invariant" | "decreases")
                || self.tokens.get(self.pos + 1).is_some_and(|next| {
                    matches!(next.kind, TokenKind::Eq | TokenKind::Dot)
                        || (next.kind == TokenKind::LParen
                            && usize::try_from(next.span.col.saturating_sub(self.tokens[self.pos].span.col)) == Ok(word.len()))
                })
            {
                break;
            }
            if word == "decreases" && !is_while {
                return self.err("only while loops accept decreases");
            }
            let span = self.advance().span;
            let value = self.parse_expr()?;
            let expr = Expr::Call {
                callee: format!("$spec.{word}"),
                args: vec![operand(value, None)],
                type_args: vec![],
                span,
            };
            body.push(Stmt::Expr { expr, span });
            self.skip_newlines();
            if word == "decreases" {
                break;
            }
        }
        body.extend(self.parse_block(&[TokenKind::End])?);
        Ok(body)
    }

    /// Contextual `decreases <expr>` header on a function (same guard as `while` loops).
    pub(super) fn at_fn_decreases(&self) -> bool {
        matches!(self.peek_kind(), TokenKind::Ident(w) if w == "decreases")
            && !self.tokens.get(self.pos + 1).is_some_and(|next| {
                matches!(next.kind, TokenKind::Eq | TokenKind::Dot)
                    || (next.kind == TokenKind::LParen
                        && usize::try_from(next.span.col.saturating_sub(self.tokens[self.pos].span.col))
                            == Ok("decreases".len()))
            })
    }

    /// True at contextual `unsafe do ... end` (never matches `unsafe` used as a variable/call).
    pub(super) fn at_unsafe_block(&self) -> bool {
        matches!(self.peek_kind(), TokenKind::Ident(w) if w == "unsafe")
            && matches!(self.tokens.get(self.pos + 1).map(|t| &t.kind), Some(TokenKind::Do))
    }

    pub(super) fn parse_unsafe_stmt(&mut self) -> Result<Stmt, ParseError> {
        let span = self.advance().span;
        self.consume(&TokenKind::Do, "`do`")?;
        let body = self.parse_block(&[TokenKind::End])?;
        self.consume(&TokenKind::End, "`end`")?;
        Ok(Stmt::Unsafe { body, span })
    }

    pub(super) fn parse_unsafe_expr(&mut self) -> Result<Expr, ParseError> {
        let saved_parens = std::mem::take(&mut self.paren_depth);
        let stmt = self.parse_unsafe_stmt();
        self.paren_depth = saved_parens;
        self.last_expr_height = 1;
        match super::stmts::branch_stmt_to_expr(stmt?) {
            Ok(expr) => Ok(expr),
            Err(_) => self.err("expected an `unsafe do ... end` expression"),
        }
    }

    /// Record fields (with optional contextual `private`/`ghost` in either order) and
    /// contextual `invariant <expr>` clauses up to `end`.
    #[allow(clippy::type_complexity)]
    pub(super) fn parse_record_body(&mut self) -> Result<(Vec<Field>, Vec<(Expr, Span)>), ParseError> {
        let mut fields = Vec::new();
        let mut invariants = Vec::new();
        while !matches!(self.peek_kind(), TokenKind::End | TokenKind::Eof) {
            let next_is_colon = matches!(self.tokens.get(self.pos + 1).map(|t| &t.kind), Some(TokenKind::Colon));
            if matches!(self.peek_kind(), TokenKind::Ident(w) if w == "invariant") && !next_is_colon {
                let sp = self.advance().span;
                let expr = self.parse_expr()?;
                invariants.push((expr, sp));
                self.skip_newlines();
                continue;
            }
            let (mut is_private, mut is_ghost) = (false, false);
            loop {
                let next_is_ident = matches!(self.tokens.get(self.pos + 1).map(|t| &t.kind), Some(TokenKind::Ident(_)));
                match self.peek_kind() {
                    TokenKind::Ident(w) if w == "private" && !is_private && next_is_ident => {
                        is_private = true;
                        self.advance();
                    }
                    TokenKind::Ident(w) if w == "ghost" && !is_ghost && next_is_ident => {
                        is_ghost = true;
                        self.advance();
                    }
                    _ => break,
                }
            }
            let (fname, fspan) = self.expect_ident("field name")?;
            self.consume(&TokenKind::Colon, "`:`")?;
            let ty = self.parse_type()?;
            fields.push(Field { name: fname, ty, is_private, is_ghost, span: fspan });
            self.skip_newlines();
        }
        Ok((fields, invariants))
    }

    /// Parses `unsafe function`, `unsafe extern function`, `ghost function`, or `ghost choice`.
    pub(super) fn parse_modified_decl(&mut self, modifier: &str) -> Result<Item, ParseError> {
        let span = self.advance().span;
        match (modifier, self.peek_kind()) {
            ("unsafe", TokenKind::Function) => {
                let mut f = self.parse_fn(true, false)?;
                f.sig.span = span;
                Ok(Item::Fn(f))
            }
            ("unsafe", TokenKind::Extern) => {
                self.advance();
                let mut sig = self.parse_signature(true, false)?;
                sig.span = span;
                Ok(Item::ExternFn(sig))
            }
            ("ghost", TokenKind::Function) => {
                let mut f = self.parse_fn(false, true)?;
                f.sig.span = span;
                Ok(Item::Fn(f))
            }
            ("ghost", TokenKind::Choice) => {
                let mut c = self.parse_choice(true)?;
                c.span = span;
                Ok(Item::Choice(c))
            }
            ("compact", TokenKind::Record) => Ok(Item::Record(self.parse_record(false, true, span)?)),
            ("compact", TokenKind::Must) => {
                self.advance();
                Ok(Item::Record(self.parse_record(true, true, span)?))
            }
            ("unsafe", other) => self.err(format!("expected `function` or `extern` after `unsafe`, found {other}")),
            ("compact", other) => self.err(format!("expected `record` or `must record` after `compact`, found {other}")),
            (_, other) => self.err(format!("expected `function` or `choice` after `ghost`, found {other}")),
        }
    }
}
