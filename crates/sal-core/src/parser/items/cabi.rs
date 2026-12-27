use super::super::{ParseError, Parser};
use crate::ast::{FnDecl, GlobalDecl, RecordDecl, TypeAliasDecl, Visibility};
use crate::lexer::TokenKind;

impl Parser {
    // @sace-calls parse_record
    pub(super) fn parse_record_with_mods(&mut self) -> Result<RecordDecl, ParseError> {
        let start_span = self.peek().span;
        let (mut is_must, mut is_compact, mut is_c_layout, mut align) = (false, false, false, None);
        loop {
            match self.peek_kind() {
                TokenKind::Must if !is_must => {
                    is_must = true;
                    self.advance();
                }
                TokenKind::Ident(w) if w == "compact" && !is_compact => {
                    is_compact = true;
                    self.advance();
                }
                TokenKind::Ident(w) if w == "c_layout" && !is_c_layout => {
                    is_c_layout = true;
                    self.advance();
                }
                TokenKind::Ident(w) if w == "align" && align.is_none() => {
                    self.advance();
                    self.consume(&TokenKind::LParen, "`(` after `align`")?;
                    let n = match self.peek_kind().clone() {
                        TokenKind::Int(v) if v > 0 => {
                            let sp = self.advance().span;
                            u32::try_from(v).map_err(|_| ParseError {
                                line: sp.line,
                                col: sp.col,
                                message: format!("invalid `align` value `{v}`"),
                            })?
                        }
                        TokenKind::Int(v) => {
                            return self.err(format!("`align` value must be a positive integer (> 0), got `{v}`"));
                        }
                        other => {
                            return self.err(format!("expected positive integer inside `align(...)`, found {other}"));
                        }
                    };
                    self.consume(&TokenKind::RParen, "`)` after alignment")?;
                    align = Some(n);
                }
                _ => break,
            }
        }
        self.parse_record(is_must, is_compact, is_c_layout, align, start_span)
    }

    pub(super) fn parse_global_var(&mut self, is_thread_local: bool) -> Result<GlobalDecl, ParseError> {
        let span = self.advance().span;
        let kw = if is_thread_local { "thread_local" } else { "global" };
        match self.peek_kind() {
            TokenKind::Ident(w) if w == "var" => {
                self.advance();
            }
            other => return self.err(format!("expected `var` after `{kw}`, found {other}")),
        }
        let (name, _) = self.expect_ident("global variable name")?;
        self.consume(&TokenKind::Colon, "`:`")?;
        let ty = self.parse_type()?;
        self.consume(&TokenKind::Eq, "`=`")?;
        let value = self.parse_expr()?;
        Ok(GlobalDecl {
            name,
            is_thread_local,
            ty,
            value,
            namespace: Vec::new(),
            visibility: Visibility::Public,
            span,
        })
    }

    pub(super) fn parse_export_fn(&mut self) -> Result<FnDecl, ParseError> {
        let span = self.advance().span;
        let TokenKind::Str(c_name) = self.peek_kind().clone() else {
            return self.err("expected C symbol name string after `export`, e.g. `export \"c_name\" function ...`");
        };
        self.advance();
        let is_unsafe = matches!(self.peek_kind(), TokenKind::Ident(w) if w == "unsafe");
        if is_unsafe {
            self.advance();
        }
        let mut f = self.parse_fn(is_unsafe, false)?;
        f.export_name = Some(c_name);
        f.sig.span = span;
        Ok(f)
    }
}

/// `[public|private] type Name = Base [where pred]`
pub(super) fn parse_type_alias(p: &mut Parser) -> Result<TypeAliasDecl, ParseError> {
    let span = p.advance().span;
    let (name, name_span) = p.expect_ident("type alias name")?;
    if !name.starts_with(|c: char| c.is_ascii_uppercase()) {
        return Err(ParseError {
            line: name_span.line,
            col: name_span.col,
            message: format!("type alias name `{name}` must start with an uppercase letter"),
        });
    }
    p.consume(&TokenKind::Eq, "`=`")?;
    let base = p.parse_type()?;
    let predicate = if matches!(p.peek_non_newline_kind(), TokenKind::Ident(w) if w == "where") {
        p.skip_newlines();
        p.advance();
        Some(p.parse_expr()?)
    } else {
        None
    };
    Ok(TypeAliasDecl {
        visibility: Visibility::Public,
        namespace: Vec::new(),
        name,
        base,
        predicate,
        span,
    })
}
