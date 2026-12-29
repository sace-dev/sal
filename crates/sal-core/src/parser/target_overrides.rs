//! Contextual parsing for zero-`#ifdef` `default` / `target(<name>)` function body sections.

use super::{ParseError, Parser};
use crate::ast::{Stmt, TargetOverride};
use crate::lexer::TokenKind;
use crate::targets::TargetId;

const VALID_TARGETS: &str = "native, wasm, wasi, c, c11, embedded, rust, swift, kotlin, js, st, wgsl, glsl, spirv, msl, hlsl, cuda, darwin, ios, linux, android, windows";

impl Parser {
    /// True when the next tokens are a contextual `default` section header on its own line.
    fn at_default_header(&self) -> bool {
        matches!(self.peek_kind(), TokenKind::Ident(w) if w == "default")
            && matches!(
                self.tokens.get(self.pos + 1).map(|t| &t.kind),
                Some(TokenKind::Newline)
            )
    }

    /// Returns the `<name>` of a `target(<name>)` section header alone on its line.
    fn target_header_name(&self) -> Option<&str> {
        let head = self.peek();
        if !matches!(&head.kind, TokenKind::Ident(w) if w == "target") {
            return None;
        }
        let lp = self.tokens.get(self.pos + 1)?;
        let id = self.tokens.get(self.pos + 2)?;
        let rp = self.tokens.get(self.pos + 3)?;
        let after = self.tokens.get(self.pos + 4)?;
        if lp.span.line != head.span.line
            || id.span.line != head.span.line
            || rp.span.line != head.span.line
        {
            return None;
        }
        if !matches!(lp.kind, TokenKind::LParen) || !matches!(rp.kind, TokenKind::RParen) {
            return None;
        }
        if !matches!(after.kind, TokenKind::Newline | TokenKind::End | TokenKind::Eof) {
            return None;
        }
        match &id.kind {
            TokenKind::Ident(name) => Some(name.as_str()),
            _ => None,
        }
    }

    // @sace-calls target_header_name
    // @sace-calls parse_keyword
    fn at_override_section_boundary(&self, default_col: u32) -> bool {
        let Some(name) = self.target_header_name() else {
            return false;
        };
        TargetId::parse_keyword(name).is_some() || self.peek().span.col <= default_col
    }

    // @sace-calls target_header_name
    // @sace-calls parse_keyword
    fn at_known_target_override_header(&self) -> bool {
        self.target_header_name()
            .and_then(TargetId::parse_keyword)
            .is_some()
    }

    // @sace-calls parse_block_item
    // @sace-calls at_override_section_boundary
    // @sace-calls at_default_header
    fn parse_override_section(&mut self, default_col: u32) -> Result<Vec<Stmt>, ParseError> {
        self.enter_depth()?;
        let mut stmts = Vec::new();
        self.skip_newlines();
        while !matches!(self.peek_kind(), TokenKind::Eof | TokenKind::End)
            && !self.at_override_section_boundary(default_col)
        {
            if self.at_default_header() && self.peek().span.col <= default_col {
                break;
            }
            self.parse_block_item(&mut stmts)?;
            self.skip_newlines();
        }
        self.exit_depth();
        Ok(stmts)
    }

    /// Parses a function's body: either a single portable body (existing syntax) or a `default`
    /// body followed by zero or more `target(<name>)` override blocks.
    // @sace-calls at_default_header
    // @sace-calls at_override_section_boundary
    // @sace-calls at_known_target_override_header
    // @sace-calls parse_override_section
    // @sace-calls parse_block_item
    // @sace-calls parse_keyword
    pub(super) fn parse_fn_body_and_overrides(
        &mut self,
        saw_do: bool,
    ) -> Result<(Vec<Stmt>, Vec<TargetOverride>), ParseError> {
        self.skip_newlines();
        if !saw_do && self.at_default_header() {
            let default_col = self.advance().span.col;
            let default_body = self.parse_override_section(default_col)?;
            let mut overrides = Vec::new();
            loop {
                self.skip_newlines();
                if self.at_default_header() && self.peek().span.col <= default_col {
                    return self.err("duplicate `default` block in function body");
                }
                if !self.at_override_section_boundary(default_col) {
                    break;
                }
                let span = self.advance().span;
                self.consume(&TokenKind::LParen, "`(`")?;
                let (name, name_span) = self.expect_ident("target name")?;
                self.consume(&TokenKind::RParen, "`)`")?;
                let Some(target) = TargetId::parse_keyword(&name) else {
                    return Err(ParseError {
                        line: name_span.line,
                        col: name_span.col,
                        message: format!(
                            "unknown target `{name}` in `target(...)` override (expected one of: {VALID_TARGETS})"
                        ),
                    });
                };
                let body = self.parse_override_section(default_col)?;
                overrides.push(TargetOverride { target, body, span });
            }
            return Ok((default_body, overrides));
        }

        self.enter_depth()?;
        let mut stmts = Vec::new();
        while !matches!(self.peek_kind(), TokenKind::Eof | TokenKind::End) {
            if !saw_do && stmts.is_empty() && self.at_known_target_override_header() {
                self.exit_depth();
                return self.err("`target(...)` override requires a preceding `default` body");
            }
            self.parse_block_item(&mut stmts)?;
            self.skip_newlines();
        }
        self.exit_depth();
        Ok((stmts, Vec::new()))
    }
}
