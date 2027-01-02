mod cabi;

use super::generics::infer_fn_type_params;
use super::{ParseError, Parser};
use crate::ast::{
    ChoiceDecl, ChoiceVariant, ContractClause, EffectSet, Field, FlagMember, FlagsDecl, FnDecl,
    FnSig, Item, Param, RecordDecl, Span, TestDecl, TypeExpr, UnitDecl, Visibility,
};
use crate::lexer::TokenKind;
use cabi::parse_type_alias;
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
                let default = if matches!(self.peek_kind(), TokenKind::Eq) {
                    self.advance();
                    self.skip_newlines();
                    Some(self.parse_expr()?)
                } else {
                    None
                };
                params.push(Param {
                    mode,
                    name: pname,
                    ty,
                    default,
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
            gpu_stage: None,
            link_name: None,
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
        is_gpu_layout: bool,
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
            is_gpu_layout,
            align,
            type_params,
            fields,
            invariants,
            span: start_span,
        })
    }

    pub(super) fn parse_choice(
        &mut self,
        is_ghost: bool,
        is_must: bool,
        start_span: Option<Span>,
    ) -> Result<ChoiceDecl, ParseError> {
        let choice_span = self.consume(&TokenKind::Choice, "`choice`")?;
        let span = start_span.unwrap_or(choice_span);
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
            is_must,
            is_ghost,
            type_params,
            variants,
            span,
        })
    }

    pub(super) fn parse_flags(&mut self) -> Result<FlagsDecl, ParseError> {
        let span = self.advance().span;
        let (name, _) = self.expect_ident("flags name")?;
        let backing = if matches!(self.peek_kind(), TokenKind::Colon) {
            self.advance();
            Some(self.parse_type()?)
        } else {
            None
        };
        self.skip_newlines();
        if matches!(self.peek_kind(), TokenKind::Do) {
            return self.err("`flags` declarations do not use `do`");
        }
        let mut members = Vec::new();
        while !matches!(self.peek_kind(), TokenKind::End | TokenKind::Eof) {
            let (mname, mspan) = self.expect_ident("flag member name")?;
            self.consume(&TokenKind::Eq, "`=`")?;
            let value = self.parse_expr()?;
            members.push(FlagMember {
                name: mname,
                value,
                span: mspan,
            });
            self.skip_newlines();
        }
        self.consume(&TokenKind::End, "`end`")?;
        Ok(FlagsDecl {
            name,
            backing,
            members,
            namespace: Vec::new(),
            visibility: Visibility::Public,
            span,
        })
    }

    pub(super) fn parse_fn(&mut self, is_unsafe: bool, is_ghost: bool) -> Result<FnDecl, ParseError> {
        let sig = self.parse_signature(is_unsafe, is_ghost)?;
        let mut contracts = Vec::new();
        let mut guarantees = Vec::new();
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
                _ if self.at_guarantees_clause() => {
                    guarantees.push(self.parse_guarantees_clause()?);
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
            guarantees,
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

    // @sace-calls parse_record_with_mods
    // @sace-calls parse_global_var
    // @sace-calls parse_export_fn
    pub fn parse_decl(&mut self) -> Result<Item, ParseError> {
        self.skip_newlines();
        match self.peek_kind() {
            TokenKind::Unit => Ok(Item::Unit(self.parse_unit()?)),
            // @sace-calls parse_type_alias
            TokenKind::Ident(word) if word == "type" => Ok(Item::TypeAlias(parse_type_alias(self)?)),
            TokenKind::Must
                if matches!(self.tokens.get(self.pos + 1).map(|t| &t.kind), Some(TokenKind::Choice)) =>
            {
                let start_span = self.advance().span;
                Ok(Item::Choice(self.parse_choice(false, true, Some(start_span))?))
            }
            TokenKind::Must | TokenKind::Record => Ok(Item::Record(self.parse_record_with_mods()?)),
            TokenKind::Ident(w) if matches!(w.as_str(), "compact" | "c_layout" | "gpu_layout" | "align") => {
                Ok(Item::Record(self.parse_record_with_mods()?))
            }
            // @sace-calls parse_const_decl
            TokenKind::Ident(w) if w == "const" => Ok(Item::Const(self.parse_const_decl()?)),
            TokenKind::Ident(w) if w == "flags" => Ok(Item::Flags(self.parse_flags()?)),
            TokenKind::Ident(w) if w == "global" => Ok(Item::Global(self.parse_global_var(false)?)),
            TokenKind::Ident(w) if w == "thread_local" => Ok(Item::Global(self.parse_global_var(true)?)),
            TokenKind::Ident(w) if w == "export" => Ok(Item::Fn(self.parse_export_fn()?)),
            // @sace-calls parse_gpu_fn
            TokenKind::Ident(w) if w == "gpu" => Ok(Item::Fn(self.parse_gpu_fn()?)),
            TokenKind::Choice => Ok(Item::Choice(self.parse_choice(false, false, None)?)),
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
                let mut link_name = match self.peek_kind().clone() {
                    TokenKind::Str(s) => { self.advance(); Some(s) }
                    _ => None,
                };
                let is_unsafe = matches!(self.peek_kind(), TokenKind::Ident(w) if w == "unsafe");
                if is_unsafe { self.advance(); }
                if link_name.is_none() && let TokenKind::Str(s) = self.peek_kind().clone() {
                    self.advance();
                    link_name = Some(s);
                }
                let mut sig = self.parse_signature(is_unsafe, false)?;
                sig.link_name = link_name;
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
                "expected top-level declaration (`unit`, `record`, `must record`, `choice`, `function`, `extern function`, `test`, `law`), found {other}"
            )),
        }
    }
}
