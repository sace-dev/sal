//! Gleam-style lowercase opaque generics: declaration type parameters (`record Box<a>`,
//! `choice Pair<a, b>`, `function f<a>(...)`), Gleam-style inference of function type
//! parameters, explicit call type arguments (`f<Int32>(x)`, `ns::Box<Int32>(value: 1)`),
//! call argument lists, and function-value types (`Fn(Int, edit Bool) returns Int`).

use super::{ParseError, Parser};
use crate::ast::{CallArg, ContractClause, EffectSet, Expr, FnParamType, FnSig, FnTypeContracts, TypeExpr, is_lowercase_ident};
use crate::lexer::{Token, TokenKind};

impl Parser {
    /// Function-value type after its `Fn` / `FnOnce` name:
    /// `(A, edit B, take C) returns R [effects none | effects [io, ...]]`.
    /// Each slot's mode defaults to `read`, `returns` is required, and a same-line `effects`
    /// clause binds to this (innermost) function type; it is pure when omitted.
    // @sace-calls take_mode
    // @sace-calls parse_type
    // @sace-calls parse_effects
    pub(super) fn parse_fn_type(&mut self, once: bool) -> Result<TypeExpr, ParseError> {
        let keyword = if once { "FnOnce" } else { "Fn" };
        self.consume(&TokenKind::LParen, "`(`")?;
        let mut params = Vec::new();
        self.skip_newlines();
        while !matches!(self.peek_kind(), TokenKind::RParen) {
            let mode = self.take_mode();
            let name = if matches!(self.peek_kind(), TokenKind::Ident(_))
                && self.tokens.get(self.pos + 1).is_some_and(|t| t.kind == TokenKind::Colon)
            {
                let (n, _) = self.expect_ident("parameter name")?;
                self.advance();
                Some(n)
            } else {
                None
            };
            let ty = self.parse_type()?;
            params.push(FnParamType { mode, name, ty });
            self.skip_newlines();
            if !matches!(self.peek_kind(), TokenKind::Comma) {
                break;
            }
            self.advance();
            self.skip_newlines();
        }
        self.consume(&TokenKind::RParen, "`)` to close the function type parameters")?;
        if !matches!(self.peek_kind(), TokenKind::Returns) {
            return self.err(format!(
                "expected `returns Type` after `{keyword}(...)`, e.g. `{keyword}(Int) returns Bool`"
            ));
        }
        self.advance();
        let ret = self.parse_type()?;
        let effects = if matches!(self.peek_kind(), TokenKind::Effects) {
            self.advance();
            self.parse_effects()?
        } else {
            EffectSet::none()
        };
        let mut clauses = Vec::new();
        loop {
            match self.peek_kind() {
                TokenKind::Requires => {
                    let sp = self.advance().span;
                    clauses.push(ContractClause::Requires(self.parse_expr()?, sp));
                }
                TokenKind::Ensures => {
                    let sp = self.advance().span;
                    clauses.push(ContractClause::Ensures(self.parse_expr()?, sp));
                }
                _ => break,
            }
        }
        Ok(TypeExpr::Fn {
            params,
            ret: Box::new(ret),
            effects: Box::new(effects),
            once,
            contracts: Box::new(FnTypeContracts(clauses)),
        })
    }

    /// Optional `<a, b>` or `<n: Int, rows: Int, t>` after a declaration name. Every parameter
    /// name must be a distinct lowercase identifier; uppercase or repeated names are rejected.
    pub fn parse_type_params(&mut self) -> Result<Vec<String>, ParseError> {
        // @sace-calls consume_type_close
        if !matches!(self.peek_kind(), TokenKind::Lt) {
            return Ok(Vec::new());
        }
        self.advance();
        let mut params: Vec<String> = Vec::new();
        let mut seen_names: Vec<String> = Vec::new();
        loop {
            let (name, span) = self.expect_ident("type parameter name")?;
            if !is_lowercase_ident(&name) {
                return Err(ParseError {
                    line: span.line,
                    col: span.col,
                    message: format!(
                        "type parameter `{name}` must be a lowercase identifier (Gleam-style, e.g. `a`, `elem`)"
                    ),
                });
            }
            if seen_names.contains(&name) {
                return Err(ParseError {
                    line: span.line,
                    col: span.col,
                    message: format!("duplicate type parameter `{name}`"),
                });
            }
            seen_names.push(name.clone());
            if matches!(self.peek_kind(), TokenKind::Colon) {
                self.advance();
                let (ty_name, ty_span) = self.expect_ident("integer generic parameter type (`Int`)")?;
                if crate::numeric::IntWidth::from_type_name(&ty_name).is_none() {
                    return Err(ParseError {
                        line: ty_span.line,
                        col: ty_span.col,
                        message: format!(
                            "generic value parameter `{name}` must have an integer type (e.g. `Int`), found `{ty_name}`"
                        ),
                    });
                }
                params.push(format!("{name}: {ty_name}"));
            } else {
                params.push(name);
            }
            if matches!(self.peek_kind(), TokenKind::Comma) {
                self.advance();
            } else {
                break;
            }
        }
        self.consume_type_close()?;
        Ok(params)
    }

    /// Start column just past the identifier token before the cursor, if any.
    fn prev_ident_end(&self) -> Option<(u32, u32)> {
        let tok = self.tokens.get(self.pos.checked_sub(1)?)?;
        let TokenKind::Ident(name) = &tok.kind else {
            return None;
        };
        let len = u32::try_from(name.chars().count()).ok()?;
        Some((tok.span.line, tok.span.col.checked_add(len)?))
    }

    /// Classifies `<T1, T2>` after an identifier when `<` touches it:
    /// - `Call` when the closing `>` / `>>` touches `(` (`f<Int32>(x)`, `ns::Box<Int32>(1)`).
    /// - `Value` when the list is non-empty and the token after `>` / `>>` cannot start an
    ///   expression (`let f = id<Int>`, `apply(id<Int>, 12)`).
    /// - `None` for comparisons (`x < y`, `a<b and c>d`, `f(a<b, c>d)`).
    /// Parentheses, modes, `returns`/`effects`, and `requires`/`ensures` contract clauses are
    /// tracked inside `Fn(...)` / `FnOnce(...)` types.
    // @sace-calls prev_ident_end
    // @sace-calls type_arg_token_ok
    // @sace-calls can_start_expression
    fn type_args_kind(&self) -> TypeArgsKind {
        let Some((line, end_col)) = self.prev_ident_end() else {
            return TypeArgsKind::None;
        };
        match self.tokens.get(self.pos) {
            Some(tok) if tok.kind == TokenKind::Lt && tok.span.line == line && tok.span.col == end_col => {}
            _ => return TypeArgsKind::None,
        }
        if self.hopeless_type_args.get(self.pos).copied().unwrap_or(true) {
            return TypeArgsKind::None;
        }
        let prev = |i: usize| i.checked_sub(1).and_then(|j| self.tokens.get(j)).map(|t| &t.kind);
        let mut depth: i64 = 0;
        let mut parens: i64 = 0;
        let mut in_contract = false;
        let mut contract_depth: i64 = 0;
        let mut idx = self.pos;
        while let Some(tok) = self.tokens.get(idx).filter(|_| idx - self.pos <= MAX_TYPE_ARG_TOKENS) {
            if in_contract {
                match tok.kind {
                    TokenKind::Newline | TokenKind::Eof => return TypeArgsKind::None,
                    TokenKind::LParen | TokenKind::LBracket => contract_depth += 1,
                    TokenKind::RParen => {
                        if contract_depth > 0 {
                            contract_depth -= 1;
                        } else if parens > 0 {
                            parens -= 1;
                            in_contract = false;
                        } else {
                            return TypeArgsKind::None;
                        }
                    }
                    TokenKind::RBracket => {
                        if contract_depth > 0 {
                            contract_depth -= 1;
                        } else {
                            return TypeArgsKind::None;
                        }
                    }
                    TokenKind::Comma if contract_depth == 0 => {
                        in_contract = false;
                    }
                    TokenKind::Gt | TokenKind::Shr if contract_depth == 0 => {
                        let width: u32 = if tok.kind == TokenKind::Shr { 2 } else { 1 };
                        let next = self.tokens.get(idx + 1);
                        let touches_paren = next.is_some_and(|n| {
                            n.kind == TokenKind::LParen
                                && n.span.line == tok.span.line
                                && Some(n.span.col) == tok.span.col.checked_add(width)
                        });
                        if touches_paren || next.is_none_or(|n| !can_start_expression(&n.kind)) {
                            depth -= i64::from(width);
                            in_contract = false;
                            if depth < 0 {
                                return TypeArgsKind::None;
                            }
                            if depth == 0 {
                                return if touches_paren { TypeArgsKind::Call } else { TypeArgsKind::Value };
                            }
                        }
                    }
                    _ => {}
                }
                idx += 1;
                continue;
            }
            let width: u32 = match tok.kind {
                TokenKind::Requires | TokenKind::Ensures => {
                    in_contract = true;
                    contract_depth = 0;
                    0
                }
                TokenKind::Lt => {
                    depth += 1;
                    0
                }
                TokenKind::Gt => {
                    depth -= 1;
                    1
                }
                TokenKind::Shr => {
                    depth -= 2;
                    2
                }
                TokenKind::LParen => {
                    parens += 1;
                    0
                }
                TokenKind::RParen if parens > 0 => {
                    parens -= 1;
                    0
                }
                TokenKind::Read | TokenKind::Edit | TokenKind::Take | TokenKind::Colon if parens > 0 => 0,
                _ if type_arg_token_ok(&tok.kind, prev(idx)) => 0,
                _ => return TypeArgsKind::None,
            };
            if depth < 0 {
                return TypeArgsKind::None;
            }
            if depth == 0 {
                let next = self.tokens.get(idx + 1);
                if next.is_some_and(|n| {
                    n.kind == TokenKind::LParen
                        && n.span.line == tok.span.line
                        && Some(n.span.col) == tok.span.col.checked_add(width)
                }) {
                    return TypeArgsKind::Call;
                }
                if idx > self.pos + 1 && next.is_none_or(|n| !can_start_expression(&n.kind)) {
                    return TypeArgsKind::Value;
                }
                return TypeArgsKind::None;
            }
            idx += 1;
        }
        TypeArgsKind::None
    }

    /// `(arg, mode arg, name: arg, name: mode arg, ...)` call arguments; newlines and a
    /// trailing comma are allowed inside the parentheses. Each argument list is one nesting
    /// level, so `f(g(h(...)))` hits the depth limit before it can exhaust the stack.
    pub(super) fn parse_args(&mut self) -> Result<Vec<CallArg>, ParseError> {
        self.consume(&TokenKind::LParen, "`(`")?;
        self.enter_depth()?;
        self.paren_depth += 1;
        let mut args = Vec::new();
        let mut max_h = 0_usize;
        self.skip_newlines();
        if !matches!(self.peek_kind(), TokenKind::RParen) {
            loop {
                self.skip_newlines();
                let sp = self.peek().span;
                let has_prefix_mode = matches!(
                    self.peek_kind(),
                    TokenKind::Read | TokenKind::Edit | TokenKind::Take
                );
                let mut mode = self.take_mode();

                // Named arg: `field: expr`, `field: take expr`, or punning `field:` before `,`/`)`
                let (name, expr) = if matches!(self.peek_kind(), TokenKind::Ident(_))
                    && self
                        .tokens
                        .get(self.pos + 1)
                        .is_some_and(|t| t.kind == TokenKind::Colon)
                {
                    let (n, nspan) = self.expect_ident("argument name")?;
                    self.advance(); // `:`
                    self.skip_newlines();
                    if matches!(self.peek_kind(), TokenKind::Comma | TokenKind::RParen) {
                        self.last_expr_height = 1;
                        (Some(n.clone()), Expr::Var(n, nspan))
                    } else {
                        if matches!(
                            self.peek_kind(),
                            TokenKind::Read | TokenKind::Edit | TokenKind::Take
                        ) {
                            if has_prefix_mode {
                                return self.err("duplicate parameter mode qualifier in named argument");
                            }
                            mode = self.take_mode();
                        }
                        let expr = self.parse_expr()?;
                        (Some(n), expr)
                    }
                } else {
                    (None, self.parse_expr()?)
                };
                max_h = max_h.max(self.last_expr_height);
                args.push(CallArg {
                    mode,
                    name,
                    expr,
                    span: sp,
                });
                self.skip_newlines();
                if matches!(self.peek_kind(), TokenKind::Comma) {
                    self.advance();
                    self.skip_newlines();
                    if matches!(self.peek_non_newline_kind(), TokenKind::RParen) {
                        break;
                    }
                } else {
                    break;
                }
            }
        }
        self.paren_depth = self.paren_depth.saturating_sub(1);
        self.exit_depth();
        self.consume(&TokenKind::RParen, "`)`")?;
        self.last_expr_height = max_h;
        Ok(args)
    }

    /// True when a `(` at the cursor calls the closure value `callee` (`Expr::CallExpr`): the
    /// callee is a closure literal or ends in `)` (a call, a parenthesised expression or
    /// another indirect call), as in `makeAdder(1)(2)` or `(r.cb)(x)`. `r.cb(x)` stays a
    /// method call because the postfix `.name(` arm consumes it first.
    pub(super) fn at_indirect_call(&self, callee: &Expr) -> bool {
        let after_paren = self
            .pos
            .checked_sub(1)
            .and_then(|i| self.tokens.get(i))
            .is_some_and(|t| t.kind == TokenKind::RParen);
        matches!(self.peek_kind(), TokenKind::LParen)
            && (after_paren || matches!(callee, Expr::Closure { .. }))
    }

    /// `.field` or `.method(args)` after `receiver`, extending the postfix chain `height`.
    // @sace-calls parse_args
    pub(super) fn parse_dot_suffix(&mut self, receiver: Expr, height: &mut usize) -> Result<Expr, ParseError> {
        let span = self.advance().span;
        let (field, _) = self.expect_ident("field or method name")?;
        if matches!(self.peek_kind(), TokenKind::LParen) {
            let args = self.parse_args()?;
            *height = (*height).max(self.last_expr_height).saturating_add(1);
            self.check_depth(self.depth.saturating_add(*height))?;
            return Ok(Expr::MethodCall { receiver: Box::new(receiver), method: field, args, span });
        }
        *height = height.saturating_add(1);
        self.check_depth(self.depth.saturating_add(*height))?;
        Ok(Expr::FieldAccess { base: Box::new(receiver), field, span })
    }

    /// `callee(args)` through a closure value (`Expr::CallExpr`), extending the chain `height`.
    // @sace-calls parse_args
    pub(super) fn parse_indirect_call(&mut self, callee: Expr, height: &mut usize) -> Result<Expr, ParseError> {
        let span = self.peek().span;
        let args = self.parse_args()?;
        *height = (*height).max(self.last_expr_height).saturating_add(1);
        self.check_depth(self.depth.saturating_add(*height))?;
        Ok(Expr::CallExpr { callee: Box::new(callee), args, span })
    }

    /// True when the current `>` / `>>` closes an enclosing `<...>` type argument list
    /// rather than continuing a comparison inside a `Fn(...) requires ...` contract.
    pub(super) fn at_type_arg_closer(&self) -> bool {
        let Some(tok) = self.tokens.get(self.pos) else {
            return false;
        };
        let width: u32 = match tok.kind {
            TokenKind::Gt => 1,
            TokenKind::Shr => 2,
            _ => return false,
        };
        let next = self.tokens.get(self.pos + 1);
        if next.is_none_or(|n| !can_start_expression(&n.kind)) {
            return true;
        }
        next.is_some_and(|n| {
            n.kind == TokenKind::LParen
                && n.span.line == tok.span.line
                && Some(n.span.col) == tok.span.col.checked_add(width)
        })
    }

    /// Explicit call or value-position type arguments right after a name, when present.
    /// Returns `Some((type_args, is_call))` where `is_call` is true for `f<T>(...)` and false
    /// for value-position `f<T>`.
    // @sace-calls type_args_kind
    // @sace-calls parse_type_arg
    pub fn parse_call_or_value_type_args(&mut self) -> Result<Option<(Vec<TypeExpr>, bool)>, ParseError> {
        let kind = self.type_args_kind();
        if kind == TypeArgsKind::None {
            return Ok(None);
        }
        self.advance();
        self.type_arg_depth += 1;
        let mut args = Vec::new();
        let res = (|| {
            loop {
                args.push(self.parse_type_arg()?);
                if matches!(self.peek_kind(), TokenKind::Comma) {
                    self.advance();
                } else {
                    break;
                }
            }
            self.consume_type_close()?;
            Ok(())
        })();
        self.type_arg_depth = self.type_arg_depth.saturating_sub(1);
        res?;
        Ok(Some((args, kind == TypeArgsKind::Call)))
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum TypeArgsKind {
    None,
    Value,
    Call,
}

/// Whether `kind` can begin a unary or primary expression (used to disambiguate `f<T>` from
/// `a<b` / `f(a<b, c>d)`).
pub(crate) fn can_start_expression(kind: &TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::Ident(_)
            | TokenKind::Int(_)
            | TokenKind::Float(_, _)
            | TokenKind::Str(_)
            | TokenKind::InterpStr(_)
            | TokenKind::Minus
            | TokenKind::Not
            | TokenKind::Tilde
            | TokenKind::Try
            | TokenKind::LParen
            | TokenKind::LBracket
            | TokenKind::True
            | TokenKind::False
            | TokenKind::If
            | TokenKind::Match
            | TokenKind::Function
            | TokenKind::Old
    )
}

/// Most tokens a call type argument list may span, from its `<` to its closing `>`.
const MAX_TYPE_ARG_TOKENS: usize = 256;

/// Context-free type-argument tokens: names, paths, commas, integer literals, arithmetic
/// and unit-dimension operators (`+ - * / % ^`), `returns` / `effects` / `none`, and the `[`
/// of an `effects [...]` list. `<`, `>`, `>>` and the paren-tracked `(`, `)` and modes are
/// handled by the scan itself.
fn type_arg_token_ok(kind: &TokenKind, prev: Option<&TokenKind>) -> bool {
    match kind {
        TokenKind::Ident(_)
        | TokenKind::ColonColon
        | TokenKind::Comma
        | TokenKind::Int(_)
        | TokenKind::Plus
        | TokenKind::Minus
        | TokenKind::Star
        | TokenKind::Slash
        | TokenKind::Percent
        | TokenKind::Caret => true,
        TokenKind::Returns | TokenKind::Effects | TokenKind::NoneKw | TokenKind::RBracket => true,
        TokenKind::LBracket => matches!(prev, Some(TokenKind::Effects)),
        _ => false,
    }
}

/// Per token: a type argument list opened there can never close, because a token no
/// type list may contain comes before the next `>` / `>>`, or that `>` lies more than
/// [`MAX_TYPE_ARG_TOKENS`] tokens away. One backward pass, so the type-argument lookahead
/// stays linear on long lists of `a<b` comparisons.
// @sace-calls type_arg_token_ok
pub(super) fn hopeless_type_arg_starts(tokens: &[Token]) -> Vec<bool> {
    let mut out = vec![true; tokens.len()];
    let (mut next_close, mut next_bad, mut next_hard_stop) = (usize::MAX, usize::MAX, usize::MAX);
    for (idx, tok) in tokens.iter().enumerate().rev() {
        let prev = idx.checked_sub(1).and_then(|j| tokens.get(j)).map(|t| &t.kind);
        match &tok.kind {
            TokenKind::Gt | TokenKind::Shr => next_close = idx,
            TokenKind::Newline | TokenKind::Eof => next_hard_stop = idx,
            TokenKind::Requires | TokenKind::Ensures => {
                // Contract expressions inside `Fn(...) requires ...` may contain arbitrary
                // expression tokens up to the closing `>` / `>>` on the same line.
                next_bad = usize::MAX;
            }
            TokenKind::Lt
            | TokenKind::LParen
            | TokenKind::RParen
            | TokenKind::Read
            | TokenKind::Edit
            | TokenKind::Take
            | TokenKind::Colon => {}
            kind if type_arg_token_ok(kind, prev) => {}
            _ => next_bad = idx,
        }
        if let Some(slot) = out.get_mut(idx) {
            *slot = next_hard_stop < next_close
                || next_bad < next_close
                || next_close.saturating_sub(idx) > MAX_TYPE_ARG_TOKENS;
        }
    }
    out
}

/// Gleam-style implicit generics: without an explicit `<...>`, a function's type
/// parameters are the lowercase names in its parameter and return types, in order of
/// first appearance.
pub(super) fn infer_fn_type_params(sig: &FnSig) -> Vec<String> {
    let mut found = Vec::new();
    for param in &sig.params {
        param.ty.collect_type_params(&mut found);
    }
    sig.ret.collect_type_params(&mut found);
    found
}
