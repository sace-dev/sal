mod destructure;
mod exprs;
mod fibers;
mod generics;
mod interp;
mod items;
mod laws;
mod pretty;
mod specs;
mod stmts;

use crate::ast::{Expr, FnSig, Item, Module, ParamMode, Span, UseDecl, Visibility};
use crate::lexer::{Token, TokenKind, tokenize};
use thiserror::Error;

const MAX_PARSE_DEPTH: usize = 128;

#[derive(Debug, Clone, PartialEq, Eq, Error)]
#[error("parse error at {line}:{col}: {message}")]
pub struct ParseError {
    pub line: u32,
    pub col: u32,
    pub message: String,
}

pub fn parse_module(src: &str) -> Result<Module, ParseError> {
    let tokens = tokenize(src).map_err(|e| ParseError {
        line: e.line,
        col: e.col,
        message: e.message,
    })?;
    let mut p = Parser::new(tokens);
    p.parse_module()
}

pub fn parse_item(src: &str) -> Result<Item, ParseError> {
    let module = parse_module(src)?;
    if module.items.len() != 1 {
        return Err(ParseError {
            line: 1,
            col: 1,
            message: format!(
                "expected exactly 1 SAL symbol declaration, found {}",
                module.items.len()
            ),
        });
    }
    match module.items.into_iter().next() {
        Some(item) => Ok(item),
        None => Err(ParseError {
            line: 1,
            col: 1,
            message: "empty symbol source".to_string(),
        }),
    }
}

pub fn pretty_print_module(module: &Module) -> String {
    pretty::render_module(module)
}

pub fn pretty_print_item(item: &Item) -> String {
    pretty::render_item(item)
}

pub fn format_fn_sig(sig: &FnSig) -> String {
    pretty::render_signature(sig)
}

pub fn format_expr(expr: &Expr) -> String {
    pretty::render_expr(expr)
}

struct Parser {
    tokens: Vec<Token>,
    pos: usize,
    depth: usize,
    paren_depth: usize,
    type_arg_depth: usize,
    last_expr_height: usize,
    /// Per token: a call type argument list opened there can never close.
    hopeless_type_args: Vec<bool>,
    /// Record destructurings so far in the current item: numbers their private bindings
    /// (`$take0`, `$ignore1`) by source order, so reformatting never renames them.
    destructures: usize,
}

impl Parser {
    // @sace-calls hopeless_type_arg_starts
    fn new(tokens: Vec<Token>) -> Self {
        Self {
            hopeless_type_args: generics::hopeless_type_arg_starts(&tokens),
            tokens,
            pos: 0,
            depth: 0,
            paren_depth: 0,
            type_arg_depth: 0,
            last_expr_height: 0,
            destructures: 0,
        }
    }

    pub fn enter_depth(&mut self) -> Result<(), ParseError> {
        if self.depth >= MAX_PARSE_DEPTH {
            return self.err(format!(
                "maximum nesting depth ({MAX_PARSE_DEPTH}) exceeded"
            ));
        }
        self.depth += 1;
        Ok(())
    }

    pub fn check_depth(&self, total: usize) -> Result<(), ParseError> {
        if total > MAX_PARSE_DEPTH {
            return self.err(format!(
                "maximum nesting depth ({MAX_PARSE_DEPTH}) exceeded"
            ));
        }
        Ok(())
    }

    pub fn exit_depth(&mut self) {
        self.depth = self.depth.saturating_sub(1);
    }

    pub fn u128_to_i128(&self, n: u128, span: Span) -> Result<i128, ParseError> {
        i128::try_from(n).map_err(|_| ParseError {
            line: span.line,
            col: span.col,
            message: format!("integer literal `{n}` exceeds signed 128-bit literal range"),
        })
    }

    pub fn neg_u128_to_i128(&self, n: u128, span: Span) -> Result<i128, ParseError> {
        let min_mag = i128::MIN.unsigned_abs();
        if n == min_mag {
            return Ok(i128::MIN);
        }
        i128::try_from(n)
            .ok()
            .and_then(i128::checked_neg)
            .ok_or_else(|| ParseError {
                line: span.line,
                col: span.col,
                message: format!("integer literal `-{n}` exceeds signed 128-bit literal range"),
            })
    }

    pub fn peek(&self) -> &Token {
        self.tokens
            .get(self.pos)
            .unwrap_or_else(|| &self.tokens[self.tokens.len() - 1])
    }

    pub fn peek_kind(&self) -> &TokenKind {
        &self.peek().kind
    }

    pub fn peek_non_newline_kind(&self) -> &TokenKind {
        let mut idx = self.pos;
        while let Some(t) = self.tokens.get(idx) {
            if t.kind != TokenKind::Newline {
                return &t.kind;
            }
            idx += 1;
        }
        &TokenKind::Eof
    }

    pub fn advance(&mut self) -> Token {
        let tok = self.peek().clone();
        if self.pos + 1 < self.tokens.len() {
            self.pos += 1;
        }
        tok
    }

    pub fn skip_newlines(&mut self) {
        while *self.peek_kind() == TokenKind::Newline {
            self.advance();
        }
    }

    pub fn err<T>(&self, message: impl Into<String>) -> Result<T, ParseError> {
        let sp = self.peek().span;
        Err(ParseError {
            line: sp.line,
            col: sp.col,
            message: message.into(),
        })
    }

    pub fn consume(&mut self, expected: &TokenKind, label: &str) -> Result<Span, ParseError> {
        if self.peek_kind() == expected {
            Ok(self.advance().span)
        } else {
            self.err(format!("expected {label}, found {}", self.peek_kind()))
        }
    }

    /// Consume the `>` closing a generic type, splitting a lexed `>>` into two closers.
    pub fn consume_type_close(&mut self) -> Result<(), ParseError> {
        match self.peek_kind() {
            TokenKind::Gt => {
                self.advance();
                Ok(())
            }
            TokenKind::Shr => {
                if let Some(tok) = self.tokens.get_mut(self.pos) {
                    tok.kind = TokenKind::Gt;
                    tok.span.col += 1;
                }
                Ok(())
            }
            other => self.err(format!("expected `>`, found {other}")),
        }
    }

    pub fn expect_ident(&mut self, label: &str) -> Result<(String, Span), ParseError> {
        match self.peek_kind().clone() {
            TokenKind::Ident(s) => {
                let sp = self.advance().span;
                Ok((s, sp))
            }
            other => self.err(format!("expected {label}, found {other}")),
        }
    }

    pub fn take_mode(&mut self) -> ParamMode {
        match self.peek_kind() {
            TokenKind::Read => {
                self.advance();
                ParamMode::Read
            }
            TokenKind::Edit => {
                self.advance();
                ParamMode::Edit
            }
            TokenKind::Take => {
                self.advance();
                ParamMode::Take
            }
            _ => ParamMode::Read,
        }
    }

    // @sace-calls parse_items
    fn parse_module(&mut self) -> Result<Module, ParseError> {
        let mut items = Vec::new();
        self.parse_items(&[], &mut items)?;
        Ok(Module { items })
    }

    /// True when the next token is the identifier `word`. `namespace`, `use`, `public`,
    /// `private` and `test` are contextual: they stay usable as ordinary names.
    pub fn at_word(&self, word: &str) -> bool {
        matches!(self.peek_kind(), TokenKind::Ident(s) if s == word)
    }

    /// Parses `use ns::path` (open) or `use ns::path as short` (alias), accepting `::` or `.`.
    fn parse_use_item(&mut self) -> Result<UseDecl, ParseError> {
        let span = self.advance().span;
        let mut path = vec![self.expect_ident("namespace path after `use`")?.0];
        while matches!(self.peek_kind(), TokenKind::ColonColon | TokenKind::Dot) {
            self.advance();
            path.push(self.expect_ident("namespace segment")?.0);
        }
        let alias = if matches!(self.peek_kind(), TokenKind::As) {
            self.advance();
            let (short, short_span) = self.expect_ident("alias name after `as`")?;
            if path.len() == 1 && path[0] == short {
                return Err(ParseError {
                    line: short_span.line,
                    col: short_span.col,
                    message: format!("namespace alias `{short}` cannot alias itself"),
                });
            }
            Some(short)
        } else {
            None
        };
        Ok(UseDecl::new(path, alias, span))
    }

    /// Items up to `Eof` (top level) or the `end` of a `namespace a.b ... end` block.
    /// Blocks nest; every item inside receives the full namespace path.
    // @sace-calls at_word
    // @sace-calls parse_use_item
    fn parse_items(&mut self, namespace: &[String], items: &mut Vec<Item>) -> Result<(), ParseError> {
        self.skip_newlines();
        loop {
            let block_end = matches!(self.peek_kind(), TokenKind::End) && !namespace.is_empty();
            if block_end || matches!(self.peek_kind(), TokenKind::Eof) {
                break;
            }
            if self.at_word("namespace") {
                self.advance();
                let mut path = namespace.to_vec();
                let mut sep: Option<TokenKind> = None;
                loop {
                    path.push(self.expect_ident("namespace name")?.0);
                    match self.peek_kind() {
                        TokenKind::Dot | TokenKind::ColonColon => {
                            let cur = self.peek_kind().clone();
                            if let Some(prev) = &sep && *prev != cur {
                                return self.err("cannot mix `.` and `::` in a `namespace` path");
                            }
                            sep = Some(cur);
                            self.advance();
                        }
                        _ => break,
                    }
                }
                self.enter_depth()?;
                self.parse_items(&path, items)?;
                self.exit_depth();
                self.consume(&TokenKind::End, "`end` to close the `namespace` block")?;
            } else if self.at_word("use") {
                let mut item = Item::Use(self.parse_use_item()?);
                item.set_scope(namespace, Visibility::Private);
                items.push(item);
            } else {
                let has_vis = self.at_word("public") || self.at_word("private");
                let visibility = if self.at_word("private") {
                    Visibility::Private
                } else {
                    Visibility::Public
                };
                if has_vis {
                    self.advance();
                    if self.at_word("use") {
                        return self.err(
                            "`use` is lexical and cannot be marked `public` or `private`",
                        );
                    }
                }
                self.destructures = 0;
                let mut item = self.parse_decl()?;
                item.set_scope(namespace, visibility);
                items.push(item);
            }
            self.skip_newlines();
        }
        Ok(())
    }

    /// Extends `name` with `::segment` parts of a qualified path (`bank::core::Account`).
    pub fn qualified_tail(&mut self, mut name: String) -> Result<String, ParseError> {
        while matches!(self.peek_kind(), TokenKind::ColonColon) {
            self.advance();
            name.push_str("::");
            name.push_str(&self.expect_ident("name after `::`")?.0);
        }
        Ok(name)
    }

    // @sace-calls typed_int
    fn parse_magnitude(&mut self, n: u128, sp: Span) -> Result<Expr, ParseError> {
        self.last_expr_height = 1;
        if n <= i128::MAX.cast_unsigned() {
            return Ok(Expr::IntLit(self.u128_to_i128(n, sp)?, sp));
        }
        // The upper half is exactly the complement of a nonnegative signed literal.
        let v = self.u128_to_i128(!n, sp)?;
        Ok(self.typed_int("UInt128", v, true, sp))
    }

    // @sace-calls typed_int
    fn parse_int_bound(&mut self, name: &str, sp: Span) -> Option<Expr> {
        let (ty, value, complement) = match name {
            "Int128::MIN" => ("Int128", i128::MIN, false),
            "Int128::MAX" => ("Int128", i128::MAX, false),
            "UInt128::MIN" => ("UInt128", 0, false),
            "UInt128::MAX" => ("UInt128", 0, true),
            _ => return None,
        };
        Some(self.typed_int(ty, value, complement, sp))
    }

    fn typed_int(&mut self, name: &str, value: i128, complement: bool, span: Span) -> Expr {
        let expr = Box::new(Expr::IntLit(value, span));
        let cast = Expr::Cast { expr, ty: crate::ast::TypeExpr::named(name), span };
        self.last_expr_height = if complement { 3 } else { 2 };
        if complement {
            Expr::Unary { op: crate::ast::UnaryOp::BitNot, expr: Box::new(cast), span }
        } else {
            cast
        }
    }
}

mod target_overrides;
