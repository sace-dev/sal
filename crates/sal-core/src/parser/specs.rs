use super::{ParseError, Parser};
use crate::ast::{CallArg, Expr, ParamMode, Span, Stmt};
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
}
