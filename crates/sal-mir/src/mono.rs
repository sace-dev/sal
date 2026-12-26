//! Whole-program monomorphization: generic SAL in, 100% concrete SAL out.
//!
//! [`monomorphize_module`] resolves namespaces, then specializes every generic `record`,
//! `choice` and `function` reachable from the module's concrete items with a cycle-safe
//! worklist, and lowers the built-in polymorphic surface into plain declarations every
//! backend already understands:
//!
//! * `Option<T>` / `Result<T, E>` become synthesized choices `__sal_opt_<T>` /
//!   `__sal_res_<T>_S<E>` whose variants are globally unique (`<choice>__Some`, ...);
//!   `Some` / `None` / `Ok` / `Err` constructors and patterns are rewritten to them;
//! * `try e` and `isSome` / `isNone` / `isOk` / `isErr` / `unwrapOr` / `okOr` /
//!   `withContext` become explicit expression-valued `match`es that evaluate every operand
//!   exactly once, left to right;
//! * structural `==` / `!=` / `<` / `<=` / `>` / `>=` and `hash(x)` on aggregates, strings,
//!   bytes and views call synthesized pure helpers `__sal_eq_<T>` (`Bool`), `__sal_cmp_<T>`
//!   (`Int32` in `{-1, 0, 1}`) and `__sal_hash_<T>(acc: UInt64, x: T) returns UInt64`, which
//!   fold the interpreter's word stream through the runtime's
//!   `extern function sal_rt_hash_init() returns UInt64` and
//!   `extern function sal_rt_hash_mix(acc: UInt64, word: Int) returns UInt64` (declared once,
//!   only when hashing is used; the `UInt64` accumulator is the C ABI's `i64` bit pattern);
//! * closures lower to plain declarations (`closures`): every closure literal is lifted to a
//!   top-level `__sal_closure_<n>` taking its captures as leading `read` / `edit` / `take`
//!   parameters; a call passing a statically known closure to a function with a `Fn`
//!   parameter calls a specialization `__sal_ho_<n>` with static calls in place of the
//!   parameter (`closures_spec`), a `let`-bound or immediately invoked literal is called
//!   statically too (`closures_let`), and every other `Fn` value is defunctionalized into the
//!   choice `__sal_fn_<S>` (keyed on the erased ABI of `S`) dispatched by `__sal_apply_<S>`
//!   (`closures_defunc`), so zero `Fn` types, closure literals and indirect calls survive;
//! * every generic declaration is deleted.
//!
//! Non-generic items keep their exact names; synthesized items live at the top level and
//! every item is made `public` (resolution already happened). Mangled names spell concrete
//! types bijectively: `_u` escapes `_`, `_c` is `::`, `_L`/`_S`/`_R` bracket and separate
//! type arguments, `_A<elem>_S<size>_R` is a fixed array (`Box<Int32>` -> `__sal_m_Box_LInt32_R`).

#![forbid(unsafe_code)]

use std::sync::Arc;
use thiserror::Error;

mod build;
mod calls;
mod captures;
mod closures;
mod closures_defunc;
mod closures_let;
mod closures_spec;
mod derive;
mod derive_body;
mod expr;
mod infer;
mod mangle;
mod methods;
mod poly;
mod scope;
mod stmt;
mod types;

mod parallel;
use expr::FnCx;
use mangle::canon;
use sal_core::ast::{
    ContractClause, FnDecl, FnSig, Item, Module, Param, TestDecl, TypeExpr, UnitDecl, Visibility,
};
use sal_core::checker::{SymbolTable, resolve_module};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

/// Upper bound on synthesized declarations (instances and helpers) for one module.
pub const MAX_INSTANCES: usize = 4096;

/// Upper bound on the nesting depth of one instantiated type (`Box<Box<...>>`).
pub const MAX_TYPE_DEPTH: usize = 32;

/// Errors raised while monomorphizing a module (the input is expected to type-check).
#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub enum MonoError {
    #[error("monomorphization: invalid module: {0}")]
    Module(String),
    #[error("monomorphization error in `{symbol}`: {message}")]
    Type { symbol: String, message: String },
    #[error("monomorphization limit exceeded in `{symbol}`: {message}")]
    Limit { symbol: String, message: String },
}

impl MonoError {
    pub(crate) fn ty(symbol: &str, message: impl Into<String>) -> Self {
        Self::Type { symbol: symbol.to_string(), message: message.into() }
    }
}

/// Result of every monomorphization step.
pub(crate) type MonoResult<T> = Result<T, MonoError>;

/// The shape of one synthesized `record` / `choice` instance, with source field types.
#[derive(Debug, Clone)]
pub(crate) enum Shape {
    Record { fields: Vec<(String, TypeExpr)>, is_must: bool },
    /// `(target variant name, fields)` in declaration (tag) order.
    Choice(Vec<(String, Vec<(String, TypeExpr)>)>),
}

/// One pending piece of synthesis.
#[derive(Debug, Clone)]
pub(crate) enum Work {
    Fn { source: String, args: Vec<TypeExpr>, name: String },
    Type { name: String, shape: Shape },
    Helper { kind: derive::HelperKind, ty: TypeExpr, name: String },
    /// A lifted closure or higher-order specialization: `decl` rewritten under `subst` with
    /// its statically bound closure parameters `known`.
    Body { decl: Box<FnDecl>, subst: BTreeMap<String, TypeExpr>, known: BTreeMap<String, closures::Bound> },
}

/// Whole-module monomorphization state.
pub(crate) struct Mono {
    pub(crate) table: Arc<SymbolTable>,
    /// Generic and higher-order (`closures::is_template`) function declarations by name.
    fns: Arc<BTreeMap<String, FnDecl>>,
    /// Every synthesized declaration name (the cycle-safe memo).
    names: BTreeSet<String>,
    /// User item / variant names spelled like synthesized ones (`__sal_*`): see `hygienic`.
    reserved: Arc<BTreeSet<String>>,
    queue: VecDeque<Work>,
    generated: Vec<Item>,
    closures: closures::Closures,
    pub(crate) uses_hash: bool,
    /// A `Decimal` is hashed, so `sal_rt_dec_hash` is declared.
    pub(crate) uses_dec_hash: bool,
}

/// Every user item and choice-variant name in the synthesized `__sal_` namespace.
fn reserved_names(items: &[Item]) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let mut check = |n: &str| {
        if n.starts_with("__sal_") {
            out.insert(n.to_string());
        }
    };
    for item in items {
        match item {
            Item::Record(r) => check(&r.name),
            Item::Choice(c) => {
                check(&c.name);
                for v in &c.variants {
                    check(&v.name);
                }
            }
            Item::Fn(f) => check(&f.sig.name),
            Item::ExternFn(sig) => check(&sig.name),
            Item::Interface(i) => check(&i.name),
            Item::Unit(u) => check(&u.name),
            Item::TypeAlias(t) => check(&t.name),
            Item::Test(_) | Item::Law(_) | Item::Use(_) | Item::Global(_) => {}
        }
    }
    out
}

/// Monomorphizes `module` (resolving namespaces first) into a module with zero generic
/// declarations, zero `Option` / `Result` types, zero `try`, zero `Option` / `Result`
/// helper calls, zero aggregate comparisons and zero `hash` calls.
///
/// # Errors
/// Returns [`MonoError`] when the module is ill-formed (it should pass `check_module`), when a
/// generic call cannot be instantiated, or when instantiation exceeds [`MAX_INSTANCES`] /
/// [`MAX_TYPE_DEPTH`] (polymorphic recursion).
// @sace-calls concrete_item
// @sace-calls drain
// @sace-calls hash_externs
// @sace-calls new
// @sace-calls reserved_names
// @sace-calls is_template
// @sace-calls finalize_closures
pub fn monomorphize_module(module: &Module) -> Result<Module, MonoError> {
    let resolved = resolve_module(module);
    monomorphize_resolved(&resolved)
}

/// [`monomorphize_module`] when `resolved` has already been namespace-resolved.
// @sace-calls concrete_items
// @sace-calls drain
// @sace-calls finalize_closures
// @sace-calls hash_externs
// @sace-calls is_template
// @sace-calls reserved_names
pub(crate) fn monomorphize_resolved(resolved: &Module) -> Result<Module, MonoError> {
    let table = Arc::new(
        SymbolTable::from_items(resolved.items.iter()).map_err(|e| MonoError::Module(e.to_string()))?,
    );
    let fns: BTreeMap<String, FnDecl> = resolved
        .items
        .iter()
        .filter_map(|item| match item {
            Item::Fn(f) if !f.sig.type_params.is_empty() || closures::is_template(f) => {
                Some((f.sig.name.clone(), f.clone()))
            }
            _ => None,
        })
        .collect();
    let has_templates = fns.values().any(closures::is_template);
    let fns = Arc::new(fns);
    let reserved = Arc::new(reserved_names(&resolved.items));
    let mut mono = Mono {
        table,
        fns,
        names: BTreeSet::new(),
        reserved,
        queue: VecDeque::new(),
        generated: Vec::new(),
        closures: closures::Closures::default(),
        uses_hash: false,
        uses_dec_hash: false,
    };
    let mut items = parallel::concrete_items(&mut mono, &resolved.items, has_templates)?;
    mono.drain()?;
    while mono.finalize_closures()? {
        mono.drain()?;
    }
    if mono.uses_hash {
        items.extend(mono.hash_externs());
    }
    items.append(&mut mono.generated);
    for item in &mut items {
        let namespace = item.namespace_path().to_vec();
        item.set_scope(&namespace, Visibility::Public);
    }
    Ok(Module { items })
}

impl Mono {
    /// Registers a synthesized name; `false` when it already exists (memo hit).
    pub(crate) fn register(&mut self, name: &str) -> MonoResult<bool> {
        if self.names.contains(name) {
            return Ok(false);
        }
        if self.names.len() >= MAX_INSTANCES {
            return Err(MonoError::Limit {
                symbol: name.to_string(),
                message: format!("more than {MAX_INSTANCES} instantiations (polymorphic recursion?)"),
            });
        }
        self.names.insert(name.to_string());
        Ok(true)
    }

    /// `base` unless it (or a `<base>__<variant>` spelling) is a user name; otherwise the first
    /// free `__sal_<n>_<rest>` (no synthesized kind starts with a digit, so these stay unique).
    pub(crate) fn hygienic(&self, base: String) -> String {
        let clashes = |name: &str| {
            self.reserved.iter().any(|r| r == name || r.strip_prefix(name).is_some_and(|rest| rest.starts_with("__")))
        };
        if !clashes(&base) {
            return base;
        }
        let rest = base.strip_prefix("__sal_").unwrap_or(&base).to_string();
        (1u32..).map(|n| format!("__sal_{n}_{rest}")).find(|name| !clashes(name)).unwrap_or(base)
    }

    pub(crate) fn push_work(&mut self, work: Work) {
        self.queue.push_back(work);
    }

    /// Processes the worklist until no instance or helper is pending.
    // @sace-calls build_helper
    // @sace-calls instantiate_fn
    // @sace-calls type_item
    // @sace-calls concrete_fn
    fn drain(&mut self) -> MonoResult<()> {
        while let Some(work) = self.queue.pop_front() {
            let item = match work {
                Work::Fn { source, args, name } => self.instantiate_fn(&source, &args, &name)?,
                Work::Type { name, shape } => self.type_item(&name, shape)?,
                Work::Helper { kind, ty, name } => Item::Fn(self.build_helper(kind, &ty, &name)?),
                Work::Body { decl, subst, known } => Item::Fn(self.concrete_fn(&decl, &subst, known)?),
            };
            self.generated.push(item);
        }
        Ok(())
    }

    /// The concrete form of an original item; `None` for generic declarations.
    // @sace-calls canon
    // @sace-calls concrete_fn
    // @sace-calls lower_sig
    // @sace-calls lower_ty
    // @sace-calls new
    // @sace-calls ty
    // @sace-calls is_template
    fn concrete_item(&mut self, item: &Item) -> MonoResult<Option<Item>> {
        Ok(Some(match item {
            Item::Unit(u) => Item::Unit(UnitDecl { base: canon(&u.base), ..u.clone() }),
            Item::TypeAlias(t) => Item::TypeAlias(sal_core::ast::TypeAliasDecl { base: canon(&t.base), ..t.clone() }),
            Item::Record(r) if !r.type_params.is_empty() => return Ok(None),
            Item::Choice(c) if !c.type_params.is_empty() => return Ok(None),
            Item::Fn(f) if !f.sig.type_params.is_empty() || closures::is_template(f) => return Ok(None),
            // Laws are specifications; `spec` lowers them to predicate functions beforehand.
            Item::Law(_) | Item::Use(_) | Item::Global(_) => return Ok(None),
            Item::Record(r) => {
                let mut out = r.clone();
                for field in &mut out.fields {
                    field.ty = self.lower_ty(&field.ty)?;
                }
                Item::Record(out)
            }
            Item::Choice(c) => {
                let mut out = c.clone();
                for field in out.variants.iter_mut().flat_map(|v| v.fields.iter_mut()) {
                    field.ty = self.lower_ty(&field.ty)?;
                }
                Item::Choice(out)
            }
            Item::Interface(i) => {
                let mut out = i.clone();
                for method in &mut out.methods {
                    *method = self.lower_sig(method)?;
                }
                Item::Interface(out)
            }
            Item::Fn(f) => Item::Fn(self.concrete_fn(f, &BTreeMap::new(), BTreeMap::new())?),
            Item::ExternFn(sig) if !sig.type_params.is_empty() => {
                return Err(MonoError::ty(&sig.name, "`extern` functions cannot be generic"));
            }
            Item::ExternFn(sig) => Item::ExternFn(self.lower_sig(sig)?),
            Item::Test(t) => {
                let body = self.concrete_fn(&t.as_fn(), &BTreeMap::new(), BTreeMap::new())?.body;
                Item::Test(TestDecl { body, ..t.clone() })
            }
        }))
    }

    /// A signature with every parameter and result type lowered (no body).
    // @sace-calls lower_ty
    fn lower_sig(&mut self, sig: &FnSig) -> MonoResult<FnSig> {
        let mut out = sig.clone();
        for param in &mut out.params {
            param.ty = self.lower_ty(&param.ty)?;
        }
        out.ret = self.lower_ty(&sig.ret)?;
        Ok(out)
    }

    /// One specialization of the generic function `source` at `args`, named `name`.
    // @sace-calls canon
    // @sace-calls concrete_fn
    // @sace-calls new
    // @sace-calls ty
    fn instantiate_fn(&mut self, source: &str, args: &[TypeExpr], name: &str) -> MonoResult<Item> {
        let decl = self.fns.get(source).cloned().ok_or_else(|| MonoError::ty(source, "unknown generic function"))?;
        if decl.sig.type_params.len() != args.len() {
            return Err(MonoError::ty(source, "type argument count mismatch"));
        }
        let subst: BTreeMap<String, TypeExpr> =
            decl.sig.type_params.iter().cloned().zip(args.iter().map(canon)).collect();
        let mut out = self.concrete_fn(&decl, &subst, BTreeMap::new())?;
        out.sig.name = name.to_string();
        out.sig.namespace = Vec::new();
        Ok(Item::Fn(out))
    }

    /// Rewrites a function body (and contracts) under the type substitution `subst`.
    // @sace-calls bind
    // @sace-calls bind_known
    // @sace-calls canon
    // @sace-calls contract
    // @sace-calls lower_ty
    // @sace-calls new
    // @sace-calls reserve
    // @sace-calls reserved_locals
    // @sace-calls stmts
    // @sace-calls sub
    fn concrete_fn(&mut self, decl: &FnDecl, subst: &BTreeMap<String, TypeExpr>, known: BTreeMap<String, closures::Bound>) -> MonoResult<FnDecl> {
        let ret = canon(&decl.sig.ret.substitute(subst));
        let mut cx = FnCx::new(self, &decl.sig.name, decl.sig.namespace.clone(), ret.clone(), subst.clone());
        for (name, bound) in known {
            cx.bind_known(&name, bound);
        }
        cx.reserve(stmt::reserved_locals(decl));
        let mut params = Vec::with_capacity(decl.sig.params.len());
        for param in &decl.sig.params {
            let ty = cx.sub(&param.ty);
            cx.bind(&param.name, ty.clone());
            params.push(Param { ty: cx.m.lower_ty(&ty)?, ..param.clone() });
        }
        let contracts = decl.contracts.iter().map(|c| cx.contract(c)).collect::<MonoResult<Vec<ContractClause>>>()?;
        let body = cx.stmts(&decl.body)?;
        let ret = self.lower_ty(&ret)?;
        Ok(FnDecl {
            sig: FnSig { params, ret, type_params: Vec::new(), ..decl.sig.clone() },
            export_name: None, contracts,
            body,
            target_overrides: Vec::new(),
        })
    }
}

mod defer;
