use super::{ParseError, Parser};
use crate::ast::{BinOp, Expr, Span, UnaryOp};
use crate::lexer::TokenKind;

pub(super) const UNARY_PRECEDENCE: u8 = 10;
pub(super) const POSTFIX_PRECEDENCE: u8 = 11;

pub(super) fn binary_precedence(op: BinOp) -> u8 {
    match op {
        BinOp::Implies => 0,
        BinOp::Or => 1,
        BinOp::And => 2,
        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => 3,
        BinOp::BitOr => 4,
        BinOp::BitXor => 5,
        BinOp::BitAnd => 6,
        BinOp::Shl | BinOp::Shr => 7,
        BinOp::Add | BinOp::Sub => 8,
        BinOp::Mul | BinOp::Div | BinOp::Rem => 9,
    }
}

/// Largest `count` of a repeated array literal `[value; count]`.
const MAX_ARRAY_REPEAT: u128 = 65_536;

impl Parser {
    /// `[e0, e1, ...]` or `[value; count]`; newlines and a trailing comma are allowed inside
    /// the brackets.
    // @sace-calls parse_repeat_count
    fn parse_array_lit(&mut self) -> Result<Expr, ParseError> {
        let span = self.consume(&TokenKind::LBracket, "`[`")?;
        self.paren_depth += 1;
        let mut elements = Vec::new();
        let mut repeat = None;
        let mut max_h = 0_usize;
        self.skip_newlines();
        while !matches!(self.peek_kind(), TokenKind::RBracket) {
            elements.push(self.parse_expr()?);
            max_h = max_h.max(self.last_expr_height);
            self.skip_newlines();
            if elements.len() == 1 && matches!(self.peek_kind(), TokenKind::Semi) {
                self.advance();
                self.skip_newlines();
                repeat = Some(self.parse_repeat_count()?);
                self.skip_newlines();
                break;
            }
            if !matches!(self.peek_kind(), TokenKind::Comma) {
                break;
            }
            self.advance();
            self.skip_newlines();
        }
        self.paren_depth = self.paren_depth.saturating_sub(1);
        self.consume(&TokenKind::RBracket, "`]` to close the array literal")?;
        self.last_expr_height = max_h.saturating_add(1);
        Ok(Expr::ArrayLit { elements, span, repeat })
    }

    /// The `count` of `[value; count]`: a positive integer literal, like an `Array` size.
    fn parse_repeat_count(&mut self) -> Result<usize, ParseError> {
        match self.peek_kind().clone() {
            TokenKind::Int(n) if n > 0 && n <= MAX_ARRAY_REPEAT => {
                self.advance();
                usize::try_from(n).or_else(|_| self.err(format!("invalid `[value; count]` count `{n}`")))
            }
            TokenKind::Int(n) => self.err(format!(
                "`[value; count]` count must be a positive integer of at most {MAX_ARRAY_REPEAT}, got `{n}`"
            )),
            other => self.err(format!("expected a positive integer count in `[value; count]`, found {other}")),
        }
    }

    // @sace-calls parse_if_expr
    // @sace-calls parse_match_expr
    // @sace-calls parse_array_lit
    // @sace-calls qualified_tail
    // @sace-calls parse_args
    // @sace-calls parse_quantifier
    // @sace-calls parse_magnitude
    // @sace-calls parse_int_bound
    fn parse_primary(&mut self) -> Result<Expr, ParseError> {
        match self.peek_kind().clone() {
            TokenKind::Int(n) => {
                let sp = self.advance().span;
                self.parse_magnitude(n, sp)
            }
            TokenKind::Float(f, raw) => {
                let sp = self.advance().span;
                self.last_expr_height = 1;
                Ok(Expr::FloatLit(f, raw, sp))
            }
            TokenKind::True => {
                let sp = self.advance().span;
                self.last_expr_height = 1;
                Ok(Expr::BoolLit(true, sp))
            }
            TokenKind::False => {
                let sp = self.advance().span;
                self.last_expr_height = 1;
                Ok(Expr::BoolLit(false, sp))
            }
            TokenKind::Str(s) => {
                let sp = self.advance().span;
                self.last_expr_height = 1;
                Ok(Expr::StrLit(s, sp))
            }
            TokenKind::InterpStr(parts) => {
                let sp = self.advance().span;
                // @sace-calls parse_interp_string
                self.parse_interp_string(parts, sp)
            }
            TokenKind::Old => {
                let sp = self.advance().span;
                self.consume(&TokenKind::LParen, "`(`")?;
                self.paren_depth += 1;
                self.skip_newlines();
                let inner = self.parse_expr()?;
                let next_h = self.last_expr_height.saturating_add(1);
                self.skip_newlines();
                self.paren_depth = self.paren_depth.saturating_sub(1);
                self.consume(&TokenKind::RParen, "`)`")?;
                self.check_depth(self.depth.saturating_add(next_h))?;
                self.last_expr_height = next_h;
                Ok(Expr::Old {
                    expr: Box::new(inner),
                    span: sp,
                })
            }
            TokenKind::Ident(_) if self.at_unsafe_block() => self.parse_unsafe_expr(),
            TokenKind::Ident(name) => {
                let sp = self.advance().span;
                self.parse_ident_primary(name, sp)
            }
            TokenKind::If | TokenKind::Match => {
                let saved_parens = std::mem::take(&mut self.paren_depth);
                let expr = if matches!(self.peek_kind(), TokenKind::If) {
                    self.parse_if_expr()
                } else {
                    self.parse_match_expr()
                };
                self.paren_depth = saved_parens;
                self.last_expr_height = 1;
                expr
            }
            TokenKind::LBracket => self.parse_array_lit(),
            // @sace-calls parse_closure
            TokenKind::Function => self.parse_closure(),
            TokenKind::LParen => {
                self.advance();
                self.paren_depth += 1;
                self.skip_newlines();
                let inner = self.parse_expr()?;
                self.skip_newlines();
                self.paren_depth = self.paren_depth.saturating_sub(1);
                self.consume(&TokenKind::RParen, "`)`")?;
                Ok(inner)
            }
            other => self.err(format!("expected expression, found {other}")),
        }
    }

    /// Out-of-line helper for identifier primaries so `parse_primary`'s stack frame stays small
    /// on deep recursive expressions (e.g. nested parentheses / call chains).
    #[inline(never)]
    fn parse_ident_primary(&mut self, name: String, sp: Span) -> Result<Expr, ParseError> {
        if matches!(name.as_str(), "forall" | "exists") && matches!(self.peek_kind(), TokenKind::Ident(_)) {
            return self.parse_quantifier(&name, sp);
        }
        let name = self.qualified_tail(name)?;
        if let Some(bound) = self.parse_int_bound(&name, sp) {
            return Ok(bound);
        }
        // @sace-calls parse_call_or_value_type_args
        let parsed_type_args = self.parse_call_or_value_type_args()?;
        if let Some((type_args, false)) = parsed_type_args {
            self.last_expr_height = 1;
            Ok(Expr::GenericValue { name, type_args, span: sp })
        } else if parsed_type_args.is_some() || matches!(self.peek_kind(), TokenKind::LParen) {
            let args = self.parse_args()?;
            let next_h = self.last_expr_height.saturating_add(1);
            self.check_depth(self.depth.saturating_add(next_h))?;
            self.last_expr_height = next_h;
            let type_args = parsed_type_args.map_or_else(Vec::new, |(ta, _)| ta);
            Ok(Expr::Call { callee: name, args, span: sp, type_args })
        } else {
            self.last_expr_height = 1;
            Ok(Expr::Var(name, sp))
        }
    }

    /// True at a unit suffix: `Cents`, or a qualified path whose last segment is
    /// capitalised (`money::Cents`).
    fn at_unit_suffix(&self) -> bool {
        let mut idx = self.pos;
        while let Some(TokenKind::Ident(segment)) = self.tokens.get(idx).map(|t| &t.kind) {
            if matches!(self.tokens.get(idx + 1).map(|t| &t.kind), Some(TokenKind::ColonColon)) {
                idx += 2;
                continue;
            }
            return segment.chars().next().is_some_and(|c| c.is_ascii_uppercase());
        }
        false
    }

    // Brackets are the postfix spelling of arrayGet. Preserve the argument
    // tree so existing visitors, formatters and alias checks see both operands.
    fn parse_index_suffix(&mut self, base: Expr, height: &mut usize) -> Result<Expr, ParseError> {
        let span = self.advance().span;
        self.enter_depth()?;
        let index = self.parse_expr()?;
        self.exit_depth();
        self.consume(&TokenKind::RBracket, "`]`")?;
        *height = (*height).max(self.last_expr_height).saturating_add(1);
        self.check_depth(self.depth.saturating_add(*height))?;
        let read = |expr: Expr| crate::ast::CallArg {
            mode: crate::ast::ParamMode::Read, name: None, span: expr.span(), expr,
        };
        Ok(Expr::Call { callee: "arrayGet".to_string(), args: vec![read(base), read(index)], type_args: Vec::new(), span })
    }

    fn parse_postfix(&mut self, initial: Option<Expr>) -> Result<Expr, ParseError> {
        let mut expr = match initial {
            Some(e) => {
                self.last_expr_height = 1;
                e
            }
            None => self.parse_primary()?,
        };
        let mut height = self.last_expr_height;
        loop {
            match self.peek_kind() {
                // Suffix bodies live in out-of-line helpers so this frame, which sits on
                // every nested-parenthesis recursion, stays small (see the depth tests).
                // @sace-calls parse_index_suffix
                TokenKind::LBracket => expr = self.parse_index_suffix(expr, &mut height)?,
                // @sace-calls parse_dot_suffix
                TokenKind::Dot => expr = self.parse_dot_suffix(expr, &mut height)?,
                // @sace-calls at_indirect_call
                // @sace-calls parse_indirect_call
                TokenKind::LParen if self.at_indirect_call(&expr) => {
                    expr = self.parse_indirect_call(expr, &mut height)?;
                }
                TokenKind::As => {
                    height = height.saturating_add(1);
                    self.check_depth(self.depth.saturating_add(height))?;
                    let sp = self.advance().span;
                    let ty = self.parse_cast_type()?;
                    expr = Expr::Cast {
                        expr: Box::new(expr),
                        ty,
                        span: sp,
                    };
                }
                // Unit suffix on the same line: e.g. `100 Cents`, `amount money::Cents`
                // @sace-calls at_unit_suffix
                TokenKind::Ident(_) if self.at_unit_suffix() => {
                    height = height.saturating_add(1);
                    self.check_depth(self.depth.saturating_add(height))?;
                    let sp = self.peek().span;
                    let (first, _) = self.expect_ident("unit name")?;
                    let unit = self.qualified_tail(first)?;
                    expr = Expr::UnitWrap {
                        expr: Box::new(expr),
                        unit,
                        span: sp,
                    };
                }
                _ => break,
            }
        }
        self.last_expr_height = height;
        Ok(expr)
    }

    fn parse_unary(&mut self) -> Result<Expr, ParseError> {
        match self.peek_kind() {
            TokenKind::Minus => {
                let sp = self.advance().span;
                if let TokenKind::Int(n) = *self.peek_kind() {
                    self.advance();
                    let neg = self.neg_u128_to_i128(n, sp)?;
                    return self.parse_postfix(Some(Expr::IntLit(neg, sp)));
                }
                self.enter_depth()?;
                let expr = self.parse_unary();
                self.exit_depth();
                let expr = expr?;
                let next_h = self.last_expr_height.saturating_add(1);
                self.check_depth(self.depth.saturating_add(next_h))?;
                self.last_expr_height = next_h;
                Ok(Expr::Unary {
                    op: UnaryOp::Neg,
                    expr: Box::new(expr),
                    span: sp,
                })
            }
            TokenKind::Not | TokenKind::Tilde => {
                let op = if matches!(self.peek_kind(), TokenKind::Not) {
                    UnaryOp::Not
                } else {
                    UnaryOp::BitNot
                };
                let sp = self.advance().span;
                self.enter_depth()?;
                let expr = self.parse_unary();
                self.exit_depth();
                let expr = expr?;
                let next_h = self.last_expr_height.saturating_add(1);
                self.check_depth(self.depth.saturating_add(next_h))?;
                self.last_expr_height = next_h;
                Ok(Expr::Unary {
                    op,
                    expr: Box::new(expr),
                    span: sp,
                })
            }
            TokenKind::Try => {
                let sp = self.advance().span;
                self.enter_depth()?;
                let inner = self.parse_unary();
                self.exit_depth();
                let inner = inner?;
                let next_h = self.last_expr_height.saturating_add(1);
                self.check_depth(self.depth.saturating_add(next_h))?;
                self.last_expr_height = next_h;
                Ok(Expr::Try {
                    expr: Box::new(inner),
                    span: sp,
                })
            }
            _ => self.parse_postfix(None),
        }
    }

    fn parse_or(&mut self) -> Result<Expr, ParseError> {
        // @sace-calls binary_precedence
        fn map_binop(kind: &TokenKind) -> Option<BinOp> {
            match kind {
                TokenKind::Or => Some(BinOp::Or),
                TokenKind::And => Some(BinOp::And),
                TokenKind::EqEq => Some(BinOp::Eq),
                TokenKind::NotEq => Some(BinOp::Ne),
                TokenKind::Lt => Some(BinOp::Lt),
                TokenKind::LtEq => Some(BinOp::Le),
                TokenKind::Gt => Some(BinOp::Gt),
                TokenKind::GtEq => Some(BinOp::Ge),
                TokenKind::Plus => Some(BinOp::Add),
                TokenKind::Minus => Some(BinOp::Sub),
                TokenKind::Star => Some(BinOp::Mul),
                TokenKind::Slash => Some(BinOp::Div),
                TokenKind::Percent => Some(BinOp::Rem),
                TokenKind::Amp => Some(BinOp::BitAnd),
                TokenKind::Pipe => Some(BinOp::BitOr),
                TokenKind::Caret => Some(BinOp::BitXor),
                TokenKind::Shl => Some(BinOp::Shl),
                TokenKind::Shr => Some(BinOp::Shr),
                // Contextual: `implies` is only an operator after a complete operand.
                TokenKind::Ident(word) if word == "implies" => Some(BinOp::Implies),
                _ => None,
            }
        }
        const MAX_CHAINED_CMP: usize = 10;

        let reduce_top = |parser: &Parser,
                          ops: &mut Vec<(BinOp, u8, Span)>,
                          operands: &mut Vec<(Expr, usize)>|
         -> Result<(), ParseError> {
            let Some(&(top_op, _, _)) = ops.last() else {
                return Ok(());
            };
            if top_op.is_comparison() {
                let chain_len = ops.iter().rev().take_while(|(o, _, _)| o.is_comparison()).count();
                if chain_len > MAX_CHAINED_CMP {
                    let (_, _, sp) = ops[ops.len() - chain_len];
                    return Err(ParseError {
                        line: sp.line,
                        col: sp.col,
                        message: format!(
                            "chained comparison cannot exceed {MAX_CHAINED_CMP} comparison operators"
                        ),
                    });
                }
                if chain_len >= 2 {
                    let mut chain_ops = Vec::with_capacity(chain_len);
                    let mut first_sp = Span::default();
                    for _ in 0..chain_len {
                        if let Some((op, _, sp)) = ops.pop() {
                            chain_ops.push(op);
                            first_sp = sp;
                        }
                    }
                    chain_ops.reverse();
                    let mut chain_operands = Vec::with_capacity(chain_len + 1);
                    let mut max_h = 0usize;
                    for _ in 0..=chain_len {
                        if let Some((e, h)) = operands.pop() {
                            max_h = max_h.max(h);
                            chain_operands.push(e);
                        }
                    }
                    chain_operands.reverse();
                    let next_h = max_h.saturating_add(1);
                    parser.check_depth(parser.depth.saturating_add(next_h))?;
                    operands.push((
                        Expr::ChainedCmp {
                            ops: chain_ops,
                            operands: chain_operands,
                            span: first_sp,
                        },
                        next_h,
                    ));
                    return Ok(());
                }
            }
            if let Some((prev_op, _, prev_sp)) = ops.pop()
                && let (Some((rhs, rh)), Some((lhs, lh))) = (operands.pop(), operands.pop())
            {
                let next_h = lh.max(rh).saturating_add(1);
                parser.check_depth(parser.depth.saturating_add(next_h))?;
                operands.push((
                    Expr::Binary {
                        op: prev_op,
                        lhs: Box::new(lhs),
                        rhs: Box::new(rhs),
                        span: prev_sp,
                    },
                    next_h,
                ));
            }
            Ok(())
        };

        let first = self.parse_unary()?;
        let mut operands = vec![(first, self.last_expr_height)];
        let mut ops: Vec<(BinOp, u8, Span)> = Vec::new();
        loop {
            let op = if let Some(op) = map_binop(self.peek_kind()) {
                if self.type_arg_depth > 0
                    && self.paren_depth == 0
                    && matches!(op, BinOp::Gt | BinOp::Shr)
                    && self.at_type_arg_closer()
                {
                    break;
                }
                op
            } else if *self.peek_kind() == TokenKind::Newline
                && let Some(op) = map_binop(self.peek_non_newline_kind())
                && (!matches!(op, BinOp::Sub | BinOp::Implies) || self.paren_depth > 0)
            {
                self.skip_newlines();
                op
            } else {
                break;
            };
            let prec = binary_precedence(op);
            let sp = self.advance().span;
            // `implies` is right-associative; comparison operators chain together; every other
            // operator is left-associative.
            while ops.last().is_some_and(|&(_, top_prec, _)| {
                top_prec > prec
                    || (top_prec == prec && op != BinOp::Implies && !op.is_comparison())
            }) {
                reduce_top(self, &mut ops, &mut operands)?;
            }
            self.check_depth(self.depth.saturating_add(ops.len()).saturating_add(1))?;
            ops.push((op, prec, sp));
            self.skip_newlines();
            let rhs = self.parse_unary()?;
            operands.push((rhs, self.last_expr_height));
        }
        while !ops.is_empty() {
            reduce_top(self, &mut ops, &mut operands)?;
        }
        match operands.pop() {
            Some((expr, h)) => {
                self.last_expr_height = h;
                Ok(expr)
            }
            None => self.err("expected expression"),
        }
    }

    pub fn parse_expr(&mut self) -> Result<Expr, ParseError> {
        self.enter_depth()?;
        let res = self.parse_or();
        self.exit_depth();
        res
    }
}
