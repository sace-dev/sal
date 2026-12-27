//! Type lowering: concrete source types (`Option<Int>`, `Box<Int32>`) to monomorphic target
//! types (`__sal_opt_Int`, `__sal_m_Box_LInt32_R`), registering every instance on first use.

use super::build::{named, signature};
use super::mangle::{canon, instance_name, option_name, result_name, type_depth, variant_name};
use super::{MAX_TYPE_DEPTH, Mono, MonoError, MonoResult, Shape, Work};
use sal_core::ast::{
    ChoiceDecl, ChoiceVariant, Field, Item, RecordDecl, Span, TypeExpr, Visibility, is_type_param_name,
};

/// `(source variant name, payload fields)` of a choice-like type, in tag order.
pub(crate) type Variants = Vec<(String, Vec<(String, TypeExpr)>)>;

impl Mono {
    /// True for a user `record` / `choice` declared with type parameters.
    pub(crate) fn is_generic_decl(&self, name: &str) -> bool {
        self.table.decl_type_params(name).is_some_and(|params| !params.is_empty())
    }

    /// The monomorphic spelling of a concrete source type.
    // @sace-calls canon
    // @sace-calls decl_instance
    // @sace-calls is_generic_decl
    // @sace-calls named
    // @sace-calls new
    // @sace-calls option_instance
    // @sace-calls result_instance
    // @sace-calls ty
    // @sace-calls fn_family
    pub(crate) fn lower_ty(&mut self, ty: &TypeExpr) -> MonoResult<TypeExpr> {
        let ty = canon(ty);
        Ok(match &ty {
            TypeExpr::Named(name) if is_type_param_name(name) => {
                return Err(MonoError::ty(name, format!("unbound type parameter `{name}`")));
            }
            TypeExpr::Named(_) => ty,
            TypeExpr::Generic { name, args } => match (name.as_str(), args.as_slice()) {
                ("Option", [payload]) => named(&self.option_instance(payload)?),
                ("Result", [ok, err]) => named(&self.result_instance(ok, err)?),
                _ if self.is_generic_decl(name) => named(&self.decl_instance(name, args)?),
                _ => TypeExpr::Generic {
                    name: name.clone(),
                    args: args.iter().map(|arg| self.lower_ty(arg)).collect::<MonoResult<_>>()?,
                },
            },
            TypeExpr::Array { elem, size } => TypeExpr::Array { elem: Box::new(self.lower_ty(elem)?), size: *size },
            TypeExpr::Fn { .. } => named(&self.fn_family(&ty)?),
        })
    }

    // @sace-calls type_depth
    fn check_depth(ty: &TypeExpr) -> MonoResult<()> {
        if type_depth(ty) > MAX_TYPE_DEPTH {
            return Err(MonoError::Limit {
                symbol: ty.to_string(),
                message: format!("instantiated type nests deeper than {MAX_TYPE_DEPTH} levels (polymorphic recursion?)"),
            });
        }
        Ok(())
    }

    /// Registers a synthesized choice-like instance `name` with `variants`.
    // @sace-calls check_depth
    // @sace-calls push_work
    // @sace-calls register
    // @sace-calls variant_name
    fn choice_instance_of(&mut self, name: String, source: &TypeExpr, variants: Variants) -> MonoResult<String> {
        Self::check_depth(source)?;
        if self.register(&name)? {
            let variants = variants.into_iter().map(|(v, fields)| (variant_name(&name, &v), fields)).collect();
            self.push_work(Work::Type { name: name.clone(), shape: Shape::Choice(variants) });
        }
        Ok(name)
    }

    /// `__sal_opt_<T>` with variants `None` (tag 0) and `Some { value: T }` (tag 1).
    // @sace-calls canon
    // @sace-calls choice_instance_of
    // @sace-calls new
    // @sace-calls option_name
    // @sace-calls hygienic
    pub(crate) fn option_instance(&mut self, payload: &TypeExpr) -> MonoResult<String> {
        let payload = canon(payload);
        let source = TypeExpr::Generic { name: "Option".into(), args: vec![payload.clone()] };
        let variants = vec![("None".into(), Vec::new()), ("Some".into(), vec![("value".into(), payload.clone())])];
        let name = self.hygienic(option_name(&payload));
        self.choice_instance_of(name, &source, variants)
    }

    /// `__sal_res_<T>_S<E>` with variants `Ok { value: T }` (tag 0), `Err { error: E }` (tag 1).
    // @sace-calls canon
    // @sace-calls choice_instance_of
    // @sace-calls result_name
    // @sace-calls hygienic
    pub(crate) fn result_instance(&mut self, ok: &TypeExpr, err: &TypeExpr) -> MonoResult<String> {
        let (ok, err) = (canon(ok), canon(err));
        let source = TypeExpr::Generic { name: "Result".into(), args: vec![ok.clone(), err.clone()] };
        let variants = vec![("Ok".into(), vec![("value".into(), ok.clone())]), ("Err".into(), vec![("error".into(), err.clone())])];
        let name = self.hygienic(result_name(&ok, &err));
        self.choice_instance_of(name, &source, variants)
    }

    /// One specialization of a generic user `record` / `choice`.
    // @sace-calls canon
    // @sace-calls check_depth
    // @sace-calls choice_instance_of
    // @sace-calls fields_of
    // @sace-calls instance_name
    // @sace-calls push_work
    // @sace-calls register
    // @sace-calls ty
    // @sace-calls hygienic
    pub(crate) fn decl_instance(&mut self, decl: &str, args: &[TypeExpr]) -> MonoResult<String> {
        let args: Vec<TypeExpr> = args.iter().map(canon).collect();
        let source = TypeExpr::Generic { name: decl.to_string(), args: args.clone() };
        let name = self.hygienic(instance_name(decl, &args));
        if let Some((_, variants)) = self.table.choice_instance(&source) {
            let variants = variants.into_iter().map(|v| (v.name, fields_of(&v.fields))).collect();
            return self.choice_instance_of(name, &source, variants);
        }
        let Some((_, fields)) = self.table.record_instance(&source) else {
            return Err(MonoError::ty(decl, format!("cannot instantiate `{source}`")));
        };
        Self::check_depth(&source)?;
        if self.register(&name)? {
            let is_must = self.table.records.get(decl).is_some_and(|r| r.is_must);
            self.push_work(Work::Type { name: name.clone(), shape: Shape::Record { fields: fields_of(&fields), is_must } });
        }
        Ok(name)
    }

    /// One specialization of a generic function, queued for body rewriting.
    // @sace-calls canon
    // @sace-calls check_depth
    // @sace-calls instance_name
    // @sace-calls push_work
    // @sace-calls register
    // @sace-calls hygienic
    pub(crate) fn fn_instance(&mut self, source: &str, args: &[TypeExpr]) -> MonoResult<String> {
        let args: Vec<TypeExpr> = args.iter().map(canon).collect();
        for arg in &args {
            Self::check_depth(arg)?;
        }
        let name = self.hygienic(instance_name(source, &args));
        if self.register(&name)? {
            self.push_work(Work::Fn { source: source.to_string(), args, name: name.clone() });
        }
        Ok(name)
    }

    /// Variants of a choice-like source type (`Option`, `Result`, user choices).
    // @sace-calls fields_of
    // @sace-calls new
    pub(crate) fn variants_of(&self, ty: &TypeExpr) -> Option<Variants> {
        match ty {
            TypeExpr::Generic { name, args } if name == "Option" && args.len() == 1 => Some(vec![
                ("None".into(), Vec::new()),
                ("Some".into(), vec![("value".into(), args[0].clone())]),
            ]),
            TypeExpr::Generic { name, args } if name == "Result" && args.len() == 2 => Some(vec![
                ("Ok".into(), vec![("value".into(), args[0].clone())]),
                ("Err".into(), vec![("error".into(), args[1].clone())]),
            ]),
            _ => {
                let (_, variants) = self.table.choice_instance(ty)?;
                Some(variants.into_iter().map(|v| (v.name, fields_of(&v.fields))).collect())
            }
        }
    }

    /// The target name of source variant `variant` of choice-like type `ty`.
    // @sace-calls decl_instance
    // @sace-calls option_instance
    // @sace-calls result_instance
    // @sace-calls variant_name
    pub(crate) fn variant_target(&mut self, ty: &TypeExpr, variant: &str) -> MonoResult<String> {
        let choice = match ty {
            TypeExpr::Generic { name, args } => match (name.as_str(), args.as_slice()) {
                ("Option", [payload]) => self.option_instance(payload)?,
                ("Result", [ok, err]) => self.result_instance(ok, err)?,
                _ => self.decl_instance(name, args)?,
            },
            _ => return Ok(variant.to_string()),
        };
        Ok(variant_name(&choice, variant))
    }

    /// Payload field types of `variant` of choice-like type `ty`.
    // @sace-calls canon
    // @sace-calls ty
    // @sace-calls variants_of
    pub(crate) fn variant_fields(&self, ty: &TypeExpr, variant: &str) -> MonoResult<Vec<TypeExpr>> {
        self.variants_of(ty)
            .and_then(|vs| vs.into_iter().find(|(name, _)| name == variant))
            .map(|(_, fields)| fields.into_iter().map(|(_, t)| canon(&t)).collect())
            .ok_or_else(|| MonoError::ty(variant, format!("unknown variant `{variant}` of `{ty}`")))
    }

    /// The declaration of a synthesized `record` / `choice` instance.
    // @sace-calls lower_ty
    // @sace-calls new
    pub(crate) fn type_item(&mut self, name: &str, shape: Shape) -> MonoResult<Item> {
        let span = Span::default();
        let lower = |m: &mut Self, fields: Vec<(String, TypeExpr)>| -> MonoResult<Vec<Field>> {
            fields.into_iter().map(|(name, ty)| Ok(Field { name, ty: m.lower_ty(&ty)?, is_private: false, is_ghost: false, span })).collect()
        };
        Ok(match shape {
            Shape::Record { fields, is_must } => Item::Record(RecordDecl {
                name: name.to_string(),
                is_must,
                is_compact: false, is_c_layout: false, is_gpu_layout: false, align: None,
                type_params: Vec::new(),
                fields: lower(self, fields)?,
                invariants: Vec::new(),
                namespace: Vec::new(),
                visibility: Visibility::Public,
                span,
            }),
            Shape::Choice(variants) => {
                let mut out = Vec::with_capacity(variants.len());
                for (variant, fields) in variants {
                    out.push(ChoiceVariant { name: variant, fields: lower(self, fields)?, span });
                }
                Item::Choice(ChoiceDecl {
                    name: name.to_string(),
                    is_ghost: false,
                    type_params: Vec::new(),
                    variants: out,
                    namespace: Vec::new(),
                    visibility: Visibility::Public,
                    span,
                })
            }
        })
    }

    /// `sal_rt_hash_init` / `sal_rt_hash_mix` declarations, plus `sal_rt_dec_hash` only when a
    /// `Decimal` is hashed (skipping user-declared ones).
    // @sace-calls named
    // @sace-calls new
    // @sace-calls signature
    pub(crate) fn hash_externs(&self) -> Vec<Item> {
        let mut decls = vec![
            signature("sal_rt_hash_init", Vec::new(), named("UInt64")),
            signature("sal_rt_hash_mix", vec![("acc", named("UInt64")), ("word", named("Int"))], named("UInt64")),
        ];
        if self.uses_dec_hash {
            decls.push(signature("sal_rt_dec_hash", vec![("acc", named("UInt64")), ("value", named("Decimal"))], named("UInt64")));
        }
        decls
            .into_iter()
            .filter(|sig| !self.table.functions.contains_key(&sig.name))
            .map(Item::ExternFn)
            .collect()
    }
}

// @sace-calls canon
fn fields_of(fields: &[Field]) -> Vec<(String, TypeExpr)> {
    fields.iter().map(|f| (f.name.clone(), canon(&f.ty))).collect()
}
