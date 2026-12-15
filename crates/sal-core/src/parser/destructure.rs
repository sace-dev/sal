//! Record destructuring moves: `let Outer(inner: Inner(t), n: count) = take o`.
//!
//! The pattern expands into a private move binding of the whole record (`$takeN: Outer = o`)
//! followed by ordinary field projections (`count = $takeN.n`). A nested pattern (P2-17c)
//! projects its field into its own private move binding (`$takeM: Inner = $takeN.inner`) and
//! expands right after it, so a nested `must` record is consumed exactly like the two-step
//! `let Outer(inner, n) = take o` + `let Inner(t) = take inner`. Private names are numbered in
//! source order, so reformatting never renames them, and no SAL program can spell them.

use super::{ParseError, Parser};
use crate::ast::{Expr, Span, Stmt, TypeExpr};
use crate::lexer::TokenKind;

impl Parser {
    /// `let Record(` or `let ns::Record(` starts a record destructuring move.
    pub(super) fn at_destructuring_take(&self) -> bool {
        let kind = |i: usize| self.tokens.get(self.pos + i).map(|t| &t.kind);
        let mut i = 2;
        while matches!(kind(i), Some(TokenKind::ColonColon)) && matches!(kind(i + 1), Some(TokenKind::Ident(_))) { i += 2; }
        matches!(kind(0), Some(TokenKind::Let)) && matches!(kind(1), Some(TokenKind::Ident(_))) && matches!(kind(i), Some(TokenKind::LParen))
    }

    /// The next private destructuring name (`$take0`, `$ignore1`, ...) in source order.
    fn private_name(&mut self, prefix: &str) -> String {
        self.destructures += 1;
        format!("{prefix}{}", self.destructures - 1)
    }

    /// `Ident(` or `Ident::Ident(` ahead: a nested record pattern in a field binding.
    fn at_nested_pattern(&self) -> bool {
        let kind = |i: usize| self.tokens.get(self.pos + i).map(|t| &t.kind);
        let mut i = 1;
        while matches!(kind(i), Some(TokenKind::ColonColon)) && matches!(kind(i + 1), Some(TokenKind::Ident(_))) { i += 2; }
        matches!(kind(0), Some(TokenKind::Ident(_))) && matches!(kind(i), Some(TokenKind::LParen))
    }

    /// `Record(field, field: name, field: Nested(..), _)` for the move binding `temp`: returns the
    /// record type and its projections (each nested pattern's expansion follows its own field).
    // @sace-calls private_name
    // @sace-calls qualified_tail
    // @sace-calls at_nested_pattern
    fn parse_record_pattern(&mut self, temp: &str, span: Span) -> Result<(TypeExpr, Vec<Stmt>), ParseError> {
        let (record, _) = self.expect_ident("record name")?;
        let record = self.qualified_tail(record)?;
        self.consume(&TokenKind::LParen, "`(`")?;
        let mut fields = Vec::new();
        while !matches!(self.peek_kind(), TokenKind::RParen) {
            let (field, _) = self.expect_ident("record field")?;
            let value = Expr::FieldAccess { base: Box::new(Expr::Var(temp.to_owned(), span)), field: field.clone(), span };
            let bound = matches!(self.peek_kind(), TokenKind::Colon);
            if bound {
                self.advance();
            }
            if bound && self.at_nested_pattern() {
                let inner = self.private_name("$take");
                let (ty, projections) = self.parse_record_pattern(&inner, span)?;
                fields.push(Stmt::Let { mutable: false, name: inner, ty: Some(ty), value, span });
                fields.extend(projections);
            } else {
                let mut name = if bound { self.expect_ident("field binding")?.0 } else { field };
                if name == "_" { name = self.private_name("$ignore"); }
                fields.push(Stmt::Let { mutable: false, name, ty: None, value, span });
            }
            if !matches!(self.peek_kind(), TokenKind::Comma) { break; }
            self.advance();
        }
        self.consume(&TokenKind::RParen, "`)`")?;
        Ok((TypeExpr::named(record), fields))
    }

    /// Expand `let Record(..) = take source` into a private move binding and its projections.
    // @sace-calls private_name
    // @sace-calls parse_record_pattern
    pub(super) fn parse_destructuring_take(&mut self, stmts: &mut Vec<Stmt>) -> Result<(), ParseError> {
        let span = self.advance().span;
        let temp = self.private_name("$take");
        let (record, fields) = self.parse_record_pattern(&temp, span)?;
        self.consume(&TokenKind::Eq, "`=`")?;
        self.consume(&TokenKind::Take, "`take`")?;
        let (source, at) = self.expect_ident("record variable")?;
        if matches!(self.peek_kind(), TokenKind::Dot) {
            return self.err(format!(
                "cannot `take` a field path of `{source}`: a destructuring move takes a whole variable; \
                 destructure `{source}` itself with a nested pattern, e.g. `let Outer(inner: Inner(..), ..) = take {source}`"
            ));
        }
        stmts.push(Stmt::Let { mutable: false, name: temp, ty: Some(record), value: Expr::Var(source, at), span });
        stmts.extend(fields);
        Ok(())
    }
}
