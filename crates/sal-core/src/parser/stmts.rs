use super::{ParseError, Parser};
use crate::ast::{EffectSet, Expr, MatchArm, Pattern, Span, Stmt, TypeExpr};
use crate::lexer::TokenKind;

impl Parser {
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
            if matches!(self.peek_kind(), TokenKind::Mut)
                || matches!(self.peek_kind(), TokenKind::Ident(word) if word == "mut")
            {
                return self.err("use `var` instead of `let mut` for mutable bindings");
            }
            (span, false)
        };
        let (name, _) = self.expect_ident("variable name")?;
        let ty = if matches!(self.peek_kind(), TokenKind::Colon) {
            self.advance();
            Some(self.parse_type()?)
        } else {
            None
        };
        self.consume(&TokenKind::Eq, "`=`")?;
        let is_take = if matches!(self.peek_kind(), TokenKind::Take) {
            self.advance();
            true
        } else {
            false
        };
        let value = self.parse_expr()?;
        Ok(Stmt::Let { mutable, is_take, name, ty, value, span })
    }

    fn parse_return(&mut self) -> Result<Stmt, ParseError> {
        let span = self.consume(&TokenKind::Return, "`return`")?;
        if matches!(self.peek_kind(), TokenKind::Newline | TokenKind::End | TokenKind::Else | TokenKind::Case | TokenKind::Eof) {
            return Ok(Stmt::Return { value: None, span });
        }
        Ok(Stmt::Return { value: Some(self.parse_expr()?), span })
    }

        pub fn parse_if_chain(&mut self, span: Span) -> Result<Stmt, ParseError> {
        self.enter_depth()?;
        let pattern = if matches!(self.peek_kind(), TokenKind::Let) {
            self.advance();
            // @sace-calls parse_pattern
            let pat = self.parse_pattern()?;
            self.consume(&TokenKind::Eq, "`=` in `if let`")?;
            Some(pat)
        } else {
            None
        };
        let cond = self.parse_expr()?;
        if matches!(self.peek_kind(), TokenKind::Ident(word) if word == "then") {
            return self.err("SAL `if` has no `then`: end the condition with a line break, put each branch on its own lines and close with `end`");
        }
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
        Ok(match pattern {
            Some(pattern) => Stmt::IfLet { pattern, scrutinee: cond, then_body, else_body, span },
            None => Stmt::If { cond, then_body, else_body, span },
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
            other => return self.err(format!("expected `in` after `for {var}`, found {other}")),
        }
        let first = self.parse_expr()?;
        if matches!(self.peek_kind(), TokenKind::DotDot | TokenKind::DotDotEq) {
            let inclusive = *self.peek_kind() == TokenKind::DotDotEq;
            self.advance();
            let end = self.parse_expr()?;
            let body = self.parse_loop_body(false)?;
            self.consume(&TokenKind::End, "`end`")?;
            return Ok(Stmt::ForRange { var, start: first, end, inclusive, body, span });
        }
        let body = self.parse_loop_body(false)?;
        self.consume(&TokenKind::End, "`end`")?;
        Ok(Stmt::ForEach { var, iter: first, body, span })
    }

    fn parse_match(&mut self) -> Result<Stmt, ParseError> {
        let span = self.consume(&TokenKind::Match, "`match`")?;
        let scrutinee = self.parse_expr()?;
        self.skip_newlines();
        let mut arms = Vec::new();
        while !matches!(self.peek_kind(), TokenKind::End | TokenKind::Eof) {
            let arm_span = self.peek().span;
            let (pattern, guard) = match self.peek_kind() {
                TokenKind::Case => {
                    self.advance();
                    // @sace-calls parse_pattern
                    let pat = self.parse_pattern()?;
                    let guard = if matches!(self.peek_kind(), TokenKind::If) {
                        self.advance();
                        Some(self.parse_expr()?)
                    } else {
                        None
                    };
                    (pat, guard)
                }
                TokenKind::Else => {
                    self.advance();
                    (Pattern::Wildcard, None)
                }
                other => {
                    return self.err(format!(
                        "expected `case <pattern>` or `else` in `match`, found {other}"
                    ));
                }
            };
            let body = self.parse_block(&[TokenKind::Case, TokenKind::Else, TokenKind::End])?;
            arms.push(MatchArm {
                pattern,
                guard,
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
        if self.at_unsafe_block() {
            return self.parse_unsafe_stmt();
        }
        // @sace-calls fiber_ahead
        // @sace-calls parse_fiber
        if let Some(kind) = self.fiber_ahead() {
            return self.parse_fiber(kind);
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

    // @sace-calls parse_destructuring_take
    // @sace-calls at_destructuring_take
    // @sace-calls parse_block_item
    pub fn parse_block(&mut self, terminators: &[TokenKind]) -> Result<Vec<Stmt>, ParseError> {
        self.enter_depth()?;
        let mut stmts = Vec::new();
        self.skip_newlines();
        while !matches!(self.peek_kind(), TokenKind::Eof)
            && !terminators.contains(self.peek_kind())
        {
            self.parse_block_item(&mut stmts)?;
            self.skip_newlines();
        }
        self.exit_depth();
        Ok(stmts)
    }
    /// `defer <stmt>` or `defer do ... end` starts a scoped cleanup action when `defer` is followed on the same line by `do` or a statement.
    fn at_defer_stmt(&self) -> bool {
        matches!(self.peek_kind(), TokenKind::Ident(word) if word == "defer")
            && self.tokens.get(self.pos + 1).is_some_and(|next| {
                next.span.line == self.peek().span.line && match &next.kind {
                    TokenKind::Do
                    | TokenKind::Let | TokenKind::If | TokenKind::Match | TokenKind::While
                    | TokenKind::For | TokenKind::Return | TokenKind::Break | TokenKind::Continue => true,
                    TokenKind::Ident(w) if w == "var" => self.tokens.get(self.pos + 2).is_some_and(|after| {
                        after.span.line == next.span.line
                            && matches!(after.kind, TokenKind::Ident(_))
                            && (self.tokens.get(self.pos + 3).is_some_and(|third| {
                                third.span.line == next.span.line
                                    && matches!(third.kind, TokenKind::Eq | TokenKind::Colon)
                            }) || self.at_record_pattern_at(2))
                    }),
                    TokenKind::Ident(w) => w == "defer" || self.tokens.get(self.pos + 2).is_some_and(|t| {
                        t.span.line == next.span.line
                            && matches!(t.kind, TokenKind::LParen | TokenKind::Dot | TokenKind::Eq | TokenKind::Lt | TokenKind::ColonColon | TokenKind::LBracket)
                    }),
                    _ => false,
                }
            })
    }
    // @sace-calls parse_destructuring_take
    // @sace-calls at_destructuring_take
    // @sace-calls parse_stmt
    fn parse_defer(&mut self) -> Result<Stmt, ParseError> {
        let span = self.advance().span;
        if matches!(self.peek_kind(), TokenKind::Do) {
            self.advance();
            let body = self.parse_block(&[TokenKind::End])?;
            self.consume(&TokenKind::End, "`end`")?;
            return Ok(Stmt::Defer { is_block: true, body, span });
        }
        let mut body = Vec::new();
        if self.at_destructuring_take() {
            self.parse_destructuring_take(&mut body)?;
        } else {
            body.push(self.parse_stmt()?);
        }
        Ok(Stmt::Defer { is_block: false, body, span })
    }
    // @sace-calls parse_destructuring_take
    // @sace-calls at_destructuring_take
    pub(super) fn parse_block_item(&mut self, stmts: &mut Vec<Stmt>) -> Result<(), ParseError> {
        if self.at_defer_stmt() {
            stmts.push(self.parse_defer()?);
        } else if self.at_destructuring_take() {
            self.parse_destructuring_take(stmts)?;
        } else {
            stmts.push(self.parse_stmt()?);
        }
        Ok(())
    }
}

/// Converts a parsed `if`/`match` statement into its expression form, turning the
/// trailing `if`/`match` statement of every branch into a value expression too.
// @sace-calls value_branch
pub(super) fn branch_stmt_to_expr(stmt: Stmt) -> Result<Expr, Box<Stmt>> {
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
        Stmt::IfLet {
            pattern,
            scrutinee,
            then_body,
            else_body,
            span,
        } => Ok(Expr::IfLet {
            pattern: Box::new(pattern),
            scrutinee: Box::new(scrutinee),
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
        Stmt::Unsafe { body, span } => Ok(Expr::Unsafe {
            body: value_branch(body),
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
