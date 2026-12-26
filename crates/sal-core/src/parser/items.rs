use super::generics::infer_fn_type_params;
use super::{ParseError, Parser};
use crate::ast::{
    ChoiceDecl, ChoiceVariant, ContractClause, EffectSet, Field, FnDecl, FnSig, GlobalDecl,
    InterfaceDecl, Item, Param, RecordDecl, Span, TestDecl, TypeExpr, UnitDecl, Visibility,
};
use crate::lexer::TokenKind;
use crate::ast::TypeAliasDecl;
use std::collections::BTreeSet;

impl Parser {
        pub fn parse_type(&mut self) -> Result<TypeExpr, ParseError> {
        // @sace-calls consume_type_close
        // @sace-calls qualified_tail
        // @sace-calls parse_fn_type
        self.enter_depth()?;
        let (name, _) = self.expect_ident("type name")?;
        let name = self.qualified_tail(name)?;
        let res = if (name == "Fn" || name == "FnOnce") && matches!(self.peek_kind(), TokenKind::LParen) {
            self.parse_fn_type(name == "FnOnce")?
        } else if matches!(self.peek_kind(), TokenKind::Lt) {
            self.advance();
            if name == "Array" {
                let elem = self.parse_type()?;
                if matches!(self.peek_kind(), TokenKind::Comma) {
                    self.advance();
                    let size = match self.peek_kind().clone() {
                        TokenKind::Int(n) if n != 0 => {
                            let sp = self.advance().span;
                            usize::try_from(n).map_err(|_| ParseError {
                                line: sp.line,
                                col: sp.col,
                                message: format!("invalid `Array` size `{n}`"),
                            })?
                        }
                        TokenKind::Int(n) => {
                            self.exit_depth();
                            return self.err(format!(
                                "`Array` size must be a positive integer (> 0), got `{n}`"
                            ));
                        }
                        other => {
                            self.exit_depth();
                            return self.err(format!(
                                "expected positive integer size in `Array<Item, size>`, found {other}"
                            ));
                        }
                    };
                    self.consume_type_close()?;
                    TypeExpr::Array {
                        elem: Box::new(elem),
                        size,
                    }
                } else {
                    self.consume_type_close()?;
                    TypeExpr::Generic {
                        name,
                        args: vec![elem],
                    }
                }
            } else {
                let mut args = Vec::new();
                loop {
                    args.push(self.parse_type()?);
                    if matches!(self.peek_kind(), TokenKind::Comma) {
                        self.advance();
                    } else {
                        break;
                    }
                }
                self.consume_type_close()?;
                TypeExpr::Generic { name, args }
            }
        } else {
            TypeExpr::Named(name)
        };
        self.exit_depth();
        Ok(res)
    }

    pub(super) fn parse_effects(&mut self) -> Result<EffectSet, ParseError> {
        if matches!(self.peek_kind(), TokenKind::NoneKw) {
            self.advance();
            return Ok(EffectSet::none());
        }
        self.consume(&TokenKind::LBracket, "`[` or `none`")?;
        let mut effects = BTreeSet::new();
        if !matches!(self.peek_kind(), TokenKind::RBracket) {
            loop {
                let (eff, esp) = self.expect_ident("effect name")?;
                if !EffectSet::is_valid_effect(&eff) {
                    return Err(ParseError {
                        line: esp.line,
                        col: esp.col,
                        message: format!(
                            "unknown effect `{eff}` (allowed effects: {})",
                            crate::builtins::effects::effect_list()
                        ),
                    });
                }
                effects.insert(eff);
                if matches!(self.peek_kind(), TokenKind::Comma) {
                    self.advance();
                } else {
                    break;
                }
            }
        }
        self.consume(&TokenKind::RBracket, "`]`")?;
        Ok(EffectSet { effects })
    }

    /// `(mode name: Type, ...)` parameters of a declaration or closure. Each mode defaults
    /// to `read`; newlines and a trailing comma are allowed inside the parentheses.
    pub(super) fn parse_params(&mut self) -> Result<Vec<Param>, ParseError> {
        self.consume(&TokenKind::LParen, "`(`")?;
        let mut params = Vec::new();
        self.skip_newlines();
        if !matches!(self.peek_kind(), TokenKind::RParen) {
            loop {
                self.skip_newlines();
                let mode = self.take_mode();
                let (pname, pspan) = self.expect_ident("parameter name")?;
                self.consume(&TokenKind::Colon, "`:`")?;
                let ty = self.parse_type()?;
                params.push(Param {
                    mode,
                    name: pname,
                    ty,
                    span: pspan,
                });
                self.skip_newlines();
                if matches!(self.peek_kind(), TokenKind::Comma) {
                    self.advance();
                    self.skip_newlines();
                    if matches!(self.peek_kind(), TokenKind::RParen) {
                        break;
                    }
                } else {
                    break;
                }
            }
        }
        self.consume(&TokenKind::RParen, "`)`")?;
        Ok(params)
    }

    // @sace-calls parse_params
    pub(super) fn parse_signature(&mut self, is_unsafe: bool, is_ghost: bool) -> Result<FnSig, ParseError> {
        if matches!(self.peek_kind(), TokenKind::Ident(w) if w == "fn") {
            return self.err(
                "SAL uses `function name(...) returns Type do ... end` — use `function` instead of `fn`",
            );
        }
        let span = self.consume(&TokenKind::Function, "`function`")?;
        let (name, _) = self.expect_ident("function name")?;
        // @sace-calls parse_type_params
        let type_params = self.parse_type_params()?;
        let params = self.parse_params()?;

        let ret = if matches!(self.peek_non_newline_kind(), TokenKind::Returns) {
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

        let mut sig = FnSig {
            namespace: Vec::new(),
            visibility: Visibility::Public,
            is_unsafe,
            is_ghost,
            name,
            type_params,
            params,
            ret,
            effects,
            span,
        };
        // @sace-calls infer_fn_type_params
        if sig.type_params.is_empty() {
            sig.type_params = infer_fn_type_params(&sig);
        }
        Ok(sig)
    }

    fn parse_unit(&mut self) -> Result<UnitDecl, ParseError> {
        let span = self.consume(&TokenKind::Unit, "`unit`")?;
        let name = self.expect_ident("unit name")?.0;
        self.consume(&TokenKind::Colon, "`:`")?;
        let base = self.parse_type()?;
        Ok(UnitDecl {
            name,
            base,
            namespace: Vec::new(),
            visibility: Visibility::Public,
            span,
        })
    }

    pub(super) fn parse_record(
        &mut self,
        is_must: bool,
        is_compact: bool,
        is_c_layout: bool,
        align: Option<u32>,
        start_span: Span,
    ) -> Result<RecordDecl, ParseError> {
        self.consume(&TokenKind::Record, "`record`")?;
        let name = self.expect_ident("record name")?.0;
        let type_params = self.parse_type_params()?;
        self.skip_newlines();
        let (fields, invariants) = self.parse_record_body()?;
        self.consume(&TokenKind::End, "`end`")?;
        Ok(RecordDecl {
            namespace: Vec::new(),
            visibility: Visibility::Public,
            name,
            is_must,
            is_compact,
            is_c_layout,
            align,
            type_params,
            fields,
            invariants,
            span: start_span,
        })
    }

    fn parse_record_with_mods(&mut self) -> Result<RecordDecl, ParseError> {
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

    fn parse_global_var(&mut self, is_thread_local: bool) -> Result<GlobalDecl, ParseError> {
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

    fn parse_export_fn(&mut self) -> Result<FnDecl, ParseError> {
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

    pub(super) fn parse_choice(&mut self, is_ghost: bool) -> Result<ChoiceDecl, ParseError> {
        let span = self.consume(&TokenKind::Choice, "`choice`")?;
        let name = self.expect_ident("choice name")?.0;
        let type_params = self.parse_type_params()?;
        self.skip_newlines();
        let mut variants = Vec::new();
        while !matches!(self.peek_kind(), TokenKind::End | TokenKind::Eof) {
            let (vname, vspan) = self.expect_ident("variant name")?;
            let mut fields = Vec::new();
            if matches!(self.peek_kind(), TokenKind::LParen) {
                self.advance();
                if !matches!(self.peek_kind(), TokenKind::RParen) {
                    loop {
                        let (fname, fspan) = self.expect_ident("variant field name")?;
                        self.consume(&TokenKind::Colon, "`:`")?;
                        let ty = self.parse_type()?;
                        fields.push(Field {
                            name: fname,
                            ty,
                            is_private: false,
                            is_ghost: false,
                            span: fspan,
                        });
                        if matches!(self.peek_kind(), TokenKind::Comma) {
                            self.advance();
                        } else {
                            break;
                        }
                    }
                }
                self.consume(&TokenKind::RParen, "`)`")?;
            }
            variants.push(ChoiceVariant {
                name: vname,
                fields,
                span: vspan,
            });
            self.skip_newlines();
        }
        self.consume(&TokenKind::End, "`end`")?;
        Ok(ChoiceDecl {
            namespace: Vec::new(),
            visibility: Visibility::Public,
            name,
            is_ghost,
            type_params,
            variants,
            span,
        })
    }

    fn parse_interface(&mut self) -> Result<InterfaceDecl, ParseError> {
        let span = self.consume(&TokenKind::Interface, "`interface`")?;
        let name = self.expect_ident("interface name")?.0;
        self.skip_newlines();
        let mut methods = Vec::new();
        while !matches!(self.peek_kind(), TokenKind::End | TokenKind::Eof) {
            let (is_unsafe, is_ghost) = match self.peek_kind() {
                TokenKind::Ident(w) if w == "unsafe" => { self.advance(); (true, false) }
                TokenKind::Ident(w) if w == "ghost" => { self.advance(); (false, true) }
                _ => (false, false),
            };
            methods.push(self.parse_signature(is_unsafe, is_ghost)?);
            self.skip_newlines();
        }
        self.consume(&TokenKind::End, "`end`")?;
        Ok(InterfaceDecl {
            namespace: Vec::new(),
            visibility: Visibility::Public,
            name,
            methods,
            span,
        })
    }

    pub(super) fn parse_fn(&mut self, is_unsafe: bool, is_ghost: bool) -> Result<FnDecl, ParseError> {
        let sig = self.parse_signature(is_unsafe, is_ghost)?;
        let mut contracts = Vec::new();
        loop {
            self.skip_newlines();
            match self.peek_kind() {
                TokenKind::Requires => {
                    let sp = self.advance().span;
                    contracts.push(ContractClause::Requires(self.parse_expr()?, sp));
                }
                TokenKind::Ensures => {
                    let sp = self.advance().span;
                    contracts.push(ContractClause::Ensures(self.parse_expr()?, sp));
                }
                _ if self.at_fn_decreases() => {
                    let sp = self.advance().span;
                    contracts.push(ContractClause::Decreases(self.parse_expr()?, sp));
                }
                _ => break,
            }
        }
        self.skip_newlines();
        let saw_do = if matches!(self.peek_kind(), TokenKind::Do) {
            self.advance();
            true
        } else {
            false
        };
        // @sace-calls parse_fn_body_and_overrides
        let (body, target_overrides) = self.parse_fn_body_and_overrides(saw_do)?;
        self.consume(&TokenKind::End, "`end`")?;
        Ok(FnDecl {
            sig,
            export_name: None,
            contracts,
            body,
            target_overrides,
        })
    }

    /// `test "name" [effects ...] [do] ... end`
    fn parse_test(&mut self) -> Result<TestDecl, ParseError> {
        let span = self.advance().span;
        let TokenKind::Str(name) = self.peek_kind().clone() else {
            return self.err("expected a test name string after `test`, e.g. `test \"adds totals\"`");
        };
        self.advance();
        self.skip_newlines();
        let effects = if matches!(self.peek_kind(), TokenKind::Effects) {
            self.advance();
            self.parse_effects()?
        } else {
            EffectSet::none()
        };
        self.skip_newlines();
        if matches!(self.peek_kind(), TokenKind::Do) {
            self.advance();
        }
        let body = self.parse_block(&[TokenKind::End])?;
        self.consume(&TokenKind::End, "`end`")?;
        Ok(TestDecl {
            name,
            effects,
            body,
            namespace: Vec::new(),
            span,
        })
    }

    pub fn parse_decl(&mut self) -> Result<Item, ParseError> {
        self.skip_newlines();
        match self.peek_kind() {
            TokenKind::Unit => Ok(Item::Unit(self.parse_unit()?)),
            // @sace-calls parse_type_alias
            TokenKind::Ident(word) if word == "type" => Ok(Item::TypeAlias(parse_type_alias(self)?)),
            TokenKind::Must | TokenKind::Record => Ok(Item::Record(self.parse_record_with_mods()?)),
            TokenKind::Ident(w) if w == "compact" || w == "c_layout" || w == "align" => {
                Ok(Item::Record(self.parse_record_with_mods()?))
            }
            TokenKind::Ident(w) if w == "global" => Ok(Item::Global(self.parse_global_var(false)?)),
            TokenKind::Ident(w) if w == "thread_local" => Ok(Item::Global(self.parse_global_var(true)?)),
            TokenKind::Ident(w) if w == "export" => Ok(Item::Fn(self.parse_export_fn()?)),
            TokenKind::Choice => Ok(Item::Choice(self.parse_choice(false)?)),
            TokenKind::Interface => Ok(Item::Interface(self.parse_interface()?)),
            TokenKind::Function => Ok(Item::Fn(self.parse_fn(false, false)?)),
            TokenKind::Ident(w) if w == "unsafe" || w == "ghost" => {
                let w = w.clone();
                self.parse_modified_decl(&w)
            }
            // @sace-calls parse_test
            TokenKind::Ident(word) if word == "test" => Ok(Item::Test(self.parse_test()?)),
            // @sace-calls parse_law
            TokenKind::Ident(word) if word == "law" => Ok(Item::Law(self.parse_law()?)),
            TokenKind::Extern => {
                let span = self.advance().span;
                let is_unsafe = matches!(self.peek_kind(), TokenKind::Ident(w) if w == "unsafe");
                if is_unsafe { self.advance(); }
                let mut sig = self.parse_signature(is_unsafe, false)?;
                sig.span = span;
                Ok(Item::ExternFn(sig))
            }
            TokenKind::Ident(word) if word == "struct" => {
                self.err("SAL uses `record Name ... end` instead of `struct`")
            }
            TokenKind::Ident(word) if word == "enum" => {
                self.err("SAL uses `choice Name ... end` instead of `enum`")
            }
            TokenKind::Ident(word) if word == "import" => {
                self.err("SAL has no `import` statements — use `use ns::path` or `use ns::path as short` for namespace shorthand")
            }
            TokenKind::Ident(word) if word == "fn" => self.err(
                "SAL uses `function name(...) returns Type do ... end` — use `function` instead of `fn`",
            ),
            TokenKind::Ident(word) if word == "def" || word == "func" => {
                self.err("SAL uses `function name(...) returns Type do ... end` for functions")
            }
            other => self.err(format!(
                "expected top-level declaration (`unit`, `record`, `must record`, `choice`, `interface`, `function`, `extern function`, `test`, `law`), found {other}"
            )),
        }
    }
}

/// `[public|private] type Name = Base [where pred]`
fn parse_type_alias(p: &mut Parser) -> Result<TypeAliasDecl, ParseError> {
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
