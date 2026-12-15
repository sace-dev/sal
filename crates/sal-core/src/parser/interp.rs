//! Parsing helper for explicit `$"..."` interpolated strings desugared into `String + String`.

use super::{ParseError, Parser};
use crate::ast::{BinOp, Expr, Span};
use crate::lexer::{InterpPart, TokenKind, tokenize};

fn rebase_span(origin: Span, offset: Span) -> Span {
    let line = origin.line.saturating_add(offset.line.saturating_sub(1));
    let col = if offset.line <= 1 {
        origin.col.saturating_add(offset.col.saturating_sub(1))
    } else {
        offset.col
    };
    Span::new(line, col)
}

impl Parser {
    /// Desugars an explicit `$"..."` token into `StrLit` and left-associated `String + String`
    /// binary expressions, inheriting active lexical `use ... as short` aliases and parse depth.
    // @sace-calls parse_embedded_expr
    pub(super) fn parse_interp_string(&mut self, parts: Vec<InterpPart>, span: Span) -> Result<Expr, ParseError> {
        if parts.is_empty() {
            self.last_expr_height = 1;
            return Ok(Expr::StrLit(String::new(), span));
        }
        let has_expr = parts.iter().any(|p| matches!(p, InterpPart::Expr(..)));
        if !has_expr {
            let mut text = String::new();
            for part in parts {
                if let InterpPart::Literal(lit) = part {
                    text.push_str(&lit);
                }
            }
            self.last_expr_height = 1;
            return Ok(Expr::StrLit(text, span));
        }

        let mut acc: Option<Expr> = None;
        let mut acc_height = 0usize;
        for part in parts {
            let (node, node_height) = match part {
                InterpPart::Literal(lit) => (Expr::StrLit(lit, span), 1usize),
                InterpPart::Expr(src, expr_span) => {
                    let expr = self.parse_embedded_expr(&src, expr_span)?;
                    (expr, self.last_expr_height)
                }
            };
            acc = Some(match acc {
                None => {
                    acc_height = node_height;
                    node
                }
                Some(lhs) => {
                    acc_height = acc_height.max(node_height).saturating_add(1);
                    self.check_depth(self.depth.saturating_add(acc_height))?;
                    Expr::Binary {
                        op: BinOp::Add,
                        lhs: Box::new(lhs),
                        rhs: Box::new(node),
                        span,
                    }
                }
            });
        }

        // Single `{expr}` with no surrounding literal (`$"{value}"`): force `String` typecheck and
        // `alloc` semantics consistently via `"" + value` rather than returning an arbitrary type.
        let result = match acc {
            Some(expr) if !matches!(&expr, Expr::Binary { op: BinOp::Add, .. }) => {
                acc_height = acc_height.saturating_add(1);
                self.check_depth(self.depth.saturating_add(acc_height))?;
                Expr::Binary {
                    op: BinOp::Add,
                    lhs: Box::new(Expr::StrLit(String::new(), span)),
                    rhs: Box::new(expr),
                    span,
                }
            }
            Some(expr) => expr,
            None => Expr::StrLit(String::new(), span),
        };
        self.last_expr_height = acc_height.max(1);
        Ok(result)
    }

    // @sace-calls rebase_span
    fn parse_embedded_expr(&mut self, src: &str, expr_span: Span) -> Result<Expr, ParseError> {
        let mut tokens = tokenize(src).map_err(|e| {
            let sp = rebase_span(expr_span, Span::new(e.line, e.col));
            ParseError { line: sp.line, col: sp.col, message: e.message }
        })?;
        for tok in &mut tokens {
            tok.span = rebase_span(expr_span, tok.span);
        }
        let mut sub = Parser::new(tokens);
        sub.depth = self.depth.saturating_add(1);
        sub.skip_newlines();
        let expr = sub.parse_expr()?;
        sub.skip_newlines();
        if *sub.peek_kind() != TokenKind::Eof {
            return sub.err(format!(
                "unexpected {} in string interpolation expression",
                sub.peek_kind()
            ));
        }
        self.last_expr_height = sub.last_expr_height;
        Ok(expr)
    }
}
