use super::{ParseError, Parser};
use crate::ast::{EffectSet, Expr, MatchArm, Pattern, Span, Stmt, TypeExpr};
use crate::lexer::TokenKind;

impl Parser {
        fn parse_pattern(&mut self) -> Result<Pattern, ParseError> {
        match self.peek_kind().clone() {
            TokenKind::Ident(s) if s == "_" => {
                self.advance();
                Ok(Pattern::Wildcard)
            }
            TokenKind::Ident(name) => {
                self.advance();
                // @sace-calls qualified_tail
                let name = self.qualified_tail(name)?;
                let mut bindings = Vec::new();
                if matches!(self.peek_kind(), TokenKind::LParen) {
                    self.advance();
                    if !matches!(self.peek_kind(), TokenKind::RParen) {
                        loop {
                            let (b, _) = self.expect_ident("pattern binding")?;
                            bindings.push(b);
                            if matches!(self.peek_kind(), TokenKind::Comma) {
                                self.advance();
                            } else {
                                break;
                            }
                        }
                    }
                    self.consume(&TokenKind::RParen, "`)`")?;
                }
                Ok(Pattern::Variant { name, bindings })
            }
            TokenKind::Int(n) => {
                self.advance();
                Ok(i128::try_from(n).map_or(Pattern::UInt128(n), Pattern::Int))
            }
            TokenKind::Minus => {
                let sp = self.advance().span;
                match self.peek_kind().clone() {
                    TokenKind::Int(n) => {
                        self.advance();
                        Ok(Pattern::Int(self.neg_u128_to_i128(n, sp)?))
                    }
                    other => self.err(format!(
                        "expected integer literal after `-` in pattern, found `{other:?}`"
                    )),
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
            other => self.err(format!("expected match pattern, found `{other:?}`")),
        }
    }

    /// `var name` starts a mutable binding; `var` stays an ordinary identifier elsewhere.
    fn at_var_decl(&self) -> bool {
        matches!(self.peek_kind(), TokenKind::Ident(word) if word == "var")
            && matches!(self.tokens.get(self.pos + 1).map(|t| &t.kind), Some(TokenKind::Ident(_)))
            && matches!(
                self.tokens.get(self.pos + 2).map(|t| &t.kind),
                Some(TokenKind::Eq | TokenKind::Colon)
            )
    }

    fn parse_let(&mut self) -> Result<Stmt, ParseError> {
        // @sace-calls at_var_decl
        let (span, mutable) = if self.at_var_decl() {
            (self.advance().span, true)
        } else {
            let span = self.consume(&TokenKind::Let, "`let`")?;
            let mutable = matches!(self.peek_kind(), TokenKind::Mut);
            if mutable {
                self.advance();
            }
            (span, mutable)
        };
        let (name, _) = self.expect_ident("variable name")?;
        let ty = if matches!(self.peek_kind(), TokenKind::Colon) {
            self.advance();
            Some(self.parse_type()?)
        } else {
            None
        };
        self.consume(&TokenKind::Eq, "`=`")?;
        let value = self.parse_expr()?;
        Ok(Stmt::Let {
            mutable,
            name,
            ty,
            value,
            span,
        })
    }

    fn parse_return(&mut self) -> Result<Stmt, ParseError> {
        let span = self.consume(&TokenKind::Return, "`return`")?;
        if matches!(
            self.peek_kind(),
            TokenKind::Newline
                | TokenKind::End
                | TokenKind::Else
                | TokenKind::Case
                | TokenKind::Eof
        ) {
            Ok(Stmt::Return { value: None, span })
        } else {
            let expr = self.parse_expr()?;
            Ok(Stmt::Return {
                value: Some(expr),
                span,
            })
        }
    }

        pub fn parse_if_chain(&mut self, span: Span) -> Result<Stmt, ParseError> {
        self.enter_depth()?;
        let cond = self.parse_expr()?;
        let then_body = self.parse_block(&[TokenKind::Else, TokenKind::End])?;
        let else_body = if matches!(self.peek_kind(), TokenKind::Else) {
            self.advance();
            if matches!(self.peek_kind(), TokenKind::If) {
                let elif_span = self.advance().span;
                vec![self.parse_if_chain(elif_span)?]
            } else {
                self.parse_block(&[TokenKind::End])?
            }
        } else {
            Vec::new()
        };
        self.exit_depth();
        Ok(Stmt::If {
            cond,
            then_body,
            else_body,
            span,
        })
    }

    fn parse_if(&mut self) -> Result<Stmt, ParseError> {
        let span = self.consume(&TokenKind::If, "`if`")?;
        let stmt = self.parse_if_chain(span)?;
        self.consume(&TokenKind::End, "`end`")?;
        Ok(stmt)
    }

    // @sace-calls branch_stmt_to_expr
    /// Anonymous closure `function(mode name: Type, ...) [returns T] [effects ...] do ... end`.
    /// `returns` defaults to `Unit` and `effects` to pure. The body is a statement block, so
    /// enclosing parentheses do not leak into its newline-sensitive operator handling.
    // @sace-calls parse_params
    // @sace-calls parse_effects
    pub(super) fn parse_closure(&mut self) -> Result<Expr, ParseError> {
        let span = self.consume(&TokenKind::Function, "`function`")?;
        if !matches!(self.peek_kind(), TokenKind::LParen) {
            return self.err(
                "expected `(` after `function` in a closure expression (named functions are top-level declarations)",
            );
        }
        self.enter_depth()?;
        let params = self.parse_params()?;
        let ret_type = if matches!(self.peek_non_newline_kind(), TokenKind::Returns) {
            self.skip_newlines();
            self.advance();
            self.parse_type()?
        } else {
            TypeExpr::unit()
        };
        self.skip_newlines();
        let effects = if matches!(self.peek_kind(), TokenKind::Effects) {
            self.advance();
            self.parse_effects()?
        } else {
            EffectSet::none()
        };
        self.skip_newlines();
        self.consume(&TokenKind::Do, "`do` to start the closure body")?;
        let saved_parens = std::mem::take(&mut self.paren_depth);
        let body = self.parse_block(&[TokenKind::End])?;
        self.paren_depth = saved_parens;
        self.consume(&TokenKind::End, "`end` to close the closure body")?;
        self.exit_depth();
        self.last_expr_height = 1;
        Ok(Expr::Closure {
            params,
            ret_type: Box::new(ret_type),
            effects: Box::new(effects),
            body,
            span,
        })
    }

    pub(super) fn parse_if_expr(&mut self) -> Result<Expr, ParseError> {
        let stmt = self.parse_if()?;
        match branch_stmt_to_expr(stmt) {
            Ok(expr) => Ok(expr),
            Err(_) => self.err("expected an `if` expression".to_string()),
        }
    }

    pub(super) fn parse_match_expr(&mut self) -> Result<Expr, ParseError> {
        let stmt = self.parse_match()?;
        match branch_stmt_to_expr(stmt) {
            Ok(expr) => Ok(expr),
            Err(_) => self.err("expected a `match` expression".to_string()),
        }
    }

    // @sace-calls parse_loop_body
    fn parse_while(&mut self) -> Result<Stmt, ParseError> {
        let span = self.consume(&TokenKind::While, "`while`")?;
        let cond = self.parse_expr()?;
        let body = self.parse_loop_body(true)?;
        self.consume(&TokenKind::End, "`end`")?;
        Ok(Stmt::While { cond, body, span })
    }

    fn parse_for(&mut self) -> Result<Stmt, ParseError> {
        let span = self.consume(&TokenKind::For, "`for`")?;
        let (var, _) = self.expect_ident("loop variable name")?;
        match self.peek_kind() {
            TokenKind::Ident(word) if word == "in" => {
                self.advance();
            }
            other => return self.err(format!("expected `in` after `for {var}`, found `{other:?}`")),
        }
        let start = self.parse_expr()?;
        self.consume(&TokenKind::DotDot, "`..` in `for` range")?;
        let end = self.parse_expr()?;
        let body = self.parse_loop_body(false)?;
        self.consume(&TokenKind::End, "`end`")?;
        Ok(Stmt::ForRange { var, start, end, body, span })
    }

    fn parse_match(&mut self) -> Result<Stmt, ParseError> {
        let span = self.consume(&TokenKind::Match, "`match`")?;
        let scrutinee = self.parse_expr()?;
        self.skip_newlines();
        let mut arms = Vec::new();
        while !matches!(self.peek_kind(), TokenKind::End | TokenKind::Eof) {
            let arm_span = self.peek().span;
            let pattern = match self.peek_kind() {
                TokenKind::Case => {
                    self.advance();
                    self.parse_pattern()?
                }
                TokenKind::Else => {
                    self.advance();
                    Pattern::Wildcard
                }
                other => {
                    return self.err(format!(
                        "expected `case <pattern>` or `else` in `match`, found `{other:?}`"
                    ));
                }
            };
            let body = self.parse_block(&[TokenKind::Case, TokenKind::Else, TokenKind::End])?;
            arms.push(MatchArm {
                pattern,
                body,
                span: arm_span,
            });
            self.skip_newlines();
        }
        self.consume(&TokenKind::End, "`end`")?;
        Ok(Stmt::Match {
            scrutinee,
            arms,
            span,
        })
    }

    fn parse_stmt(&mut self) -> Result<Stmt, ParseError> {
        // @sace-calls at_defer_stmt
        // @sace-calls at_var_decl
        // @sace-calls parse_defer
        // @sace-calls parse_for
        if self.at_defer_stmt() {
            return self.parse_defer();
        }
        if self.at_var_decl() {
            return self.parse_let();
        }
        match self.peek_kind() {
            TokenKind::Let => self.parse_let(),
            TokenKind::If => self.parse_if(),
            TokenKind::While => self.parse_while(),
            TokenKind::For => self.parse_for(),
            TokenKind::Break => Ok(Stmt::Break(self.advance().span)),
            TokenKind::Continue => Ok(Stmt::Continue(self.advance().span)),
            TokenKind::Match => self.parse_match(),
            TokenKind::Return => self.parse_return(),
            _ => {
                let expr = self.parse_expr()?;
                let span = expr.span();
                if matches!(self.peek_kind(), TokenKind::Eq) {
                    self.advance();
                    let value = self.parse_expr()?;
                    Ok(Stmt::Assign { target: expr, value, span })
                } else {
                    Ok(Stmt::Expr { expr, span })
                }
            }
        }
    }

        /// Expand once into a private move binding and ordinary field projections.
    /// The private names cannot be spelled by a SAL program.
    fn parse_record_take(&mut self, stmts: &mut Vec<Stmt>) -> Result<(), ParseError> {
        let span = self.advance().span;
        let temp = format!("$take{}", self.pos);
        let (record, _) = self.expect_ident("record name")?;
        self.consume(&TokenKind::LParen, "`(`")?;
        let mut fields = Vec::new();
        while !matches!(self.peek_kind(), TokenKind::RParen) {
            let (field, _) = self.expect_ident("record field")?;
            let mut name = if matches!(self.peek_kind(), TokenKind::Colon) {
                self.advance();
                self.expect_ident("field binding")?.0
            } else {
                field.clone()
            };
            if name == "_" { name = format!("$ignore{}", self.pos); }
            let base = Box::new(Expr::Var(temp.clone(), span));
            let value = Expr::FieldAccess { base, field, span };
            fields.push(Stmt::Let { mutable: false, name, ty: None, value, span });
            if !matches!(self.peek_kind(), TokenKind::Comma) { break; }
            self.advance();
        }
        self.consume(&TokenKind::RParen, "`)`")?;
        self.consume(&TokenKind::Eq, "`=`")?;
        self.consume(&TokenKind::Take, "`take`")?;
        let (source, at) = self.expect_ident("record variable")?;
        stmts.push(Stmt::Let { mutable: false, name: temp, ty: Some(TypeExpr::named(record)),
            value: Expr::Var(source, at), span });
        stmts.extend(fields);
        Ok(())
    }

    // @sace-calls parse_record_take
    pub fn parse_block(&mut self, terminators: &[TokenKind]) -> Result<Vec<Stmt>, ParseError> {
        self.enter_depth()?;
        let mut stmts = Vec::new();
        self.skip_newlines();
        while !matches!(self.peek_kind(), TokenKind::Eof)
            && !terminators.contains(self.peek_kind())
        {
            if self.at_defer_stmt() {
                stmts.push(self.parse_defer()?);
            } else if matches!(self.peek_kind(), TokenKind::Let)
                && matches!(self.tokens.get(self.pos + 2).map(|t| &t.kind), Some(TokenKind::LParen))
            {
                self.parse_record_take(&mut stmts)?;
            } else {
                stmts.push(self.parse_stmt()?);
            }
            self.skip_newlines();
        }
        self.exit_depth();
        Ok(stmts)
    }
    /// `defer <stmt>` starts a scoped cleanup action when `defer` is followed on the same line by a statement.
    fn at_defer_stmt(&self) -> bool {
        matches!(self.peek_kind(), TokenKind::Ident(word) if word == "defer")
            && self.tokens.get(self.pos + 1).is_some_and(|next| {
                next.span.line == self.peek().span.line && match &next.kind {
                    TokenKind::Let | TokenKind::If | TokenKind::Match | TokenKind::While
                    | TokenKind::For | TokenKind::Return | TokenKind::Break | TokenKind::Continue => true,
                    TokenKind::Ident(w) => w == "defer" || self.tokens.get(self.pos + 2).is_some_and(|t| {
                        t.span.line == next.span.line
                            && matches!(t.kind, TokenKind::LParen | TokenKind::Dot | TokenKind::Eq | TokenKind::Lt | TokenKind::ColonColon | TokenKind::LBracket)
                    }),
                    _ => false,
                }
            })
    }
    // @sace-calls parse_record_take
    // @sace-calls parse_stmt
    fn parse_defer(&mut self) -> Result<Stmt, ParseError> {
        let span = self.advance().span;
        let mut body = Vec::new();
        if matches!(self.peek_kind(), TokenKind::Let)
            && matches!(self.tokens.get(self.pos + 2).map(|t| &t.kind), Some(TokenKind::LParen))
        {
            self.parse_record_take(&mut body)?;
        } else {
            body.push(self.parse_stmt()?);
        }
        Ok(Stmt::Defer { body, span })
    }
}

/// Converts a parsed `if`/`match` statement into its expression form, turning the
/// trailing `if`/`match` statement of every branch into a value expression too.
// @sace-calls value_branch
fn branch_stmt_to_expr(stmt: Stmt) -> Result<Expr, Box<Stmt>> {
    match stmt {
        Stmt::If {
            cond,
            then_body,
            else_body,
            span,
        } => Ok(Expr::If {
            cond: Box::new(cond),
            then_body: value_branch(then_body),
            else_body: value_branch(else_body),
            span,
        }),
        Stmt::Match {
            scrutinee,
            arms,
            span,
        } => Ok(Expr::Match {
            scrutinee: Box::new(scrutinee),
            arms: arms
                .into_iter()
                .map(|arm| MatchArm {
                    body: value_branch(arm.body),
                    ..arm
                })
                .collect(),
            span,
        }),
        other => Err(Box::new(other)),
    }
}

fn value_branch(mut body: Vec<Stmt>) -> Vec<Stmt> {
    if let Some(last) = body.pop() {
        let tail = match branch_stmt_to_expr(last) {
            Ok(expr) => {
                let span = expr.span();
                Stmt::Expr { expr, span }
            }
            Err(stmt) => *stmt,
        };
        body.push(tail);
    }
    body
}
