mod decls;
mod expr;
mod fiber;
mod spans;
mod stmt;
mod types;
mod walk;

pub use decls::{
    ConstDecl, FlagMember, FlagsDecl, GlobalDecl, GpuStage, GuaranteeClause, GuaranteeItem,
    GuaranteeKind, TargetOverride,
};
pub use expr::{ArrayProjection, BinOp, CallArg, Expr, UnaryOp};
pub use fiber::{FiberArm, FiberKind, FiberStmt, FiberWait};
pub use stmt::{ContractClause, MatchArm, Pattern, Stmt};
pub use types::{EffectSet, FnParamType, FnTypeContracts, Param, ParamMode, Span, TypeBinOp, TypeExpr, is_lowercase_ident, is_type_param_name, type_param_name};
pub use walk::AstChild;

use serde::{Deserialize, Serialize};

/// Item visibility across namespaces; items are `public` unless marked `private`.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum Visibility {
    #[default]
    Public,
    /// Visible only inside the declaring namespace (and namespaces nested in it).
    Private,
}

impl std::fmt::Display for Visibility {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::Public => "public",
            Self::Private => "private",
        })
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Module {
    pub items: Vec<Item>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum Item {
    Unit(UnitDecl),
    /// `[public|private] type Name = Base [where pred]`: a refined bounded integer alias.
    TypeAlias(TypeAliasDecl),
    Record(RecordDecl),
    Choice(ChoiceDecl),
    Fn(FnDecl),
    ExternFn(FnSig),
    /// `test "name" [effects ...] ... end`, run by the interpreter's test runner.
    Test(TestDecl),
    /// `law name(params) ... end`: a pure specification (property test, proof obligation, or
    /// Lean theorem). Never executable code: ordinary lowering drops it.
    Law(LawDecl),
    /// `use stdlib::crypto` (open) or `use stdlib::json as json` (prefix alias).
    Use(UseDecl),
    /// `[public|private] (global|thread_local) var name: Type = expr`.
    Global(GlobalDecl),
    /// `[public|private] const name [: Type] = expr`.
    Const(ConstDecl),
    /// `[private] flags Name [: BackingType] ... end`.
    Flags(FlagsDecl),
}

impl Item {
    pub fn name(&self) -> &str {
        match self {
            Self::Unit(u) => &u.name,
            Self::TypeAlias(t) => &t.name,
            Self::Record(r) => &r.name,
            Self::Choice(c) => &c.name,
            Self::Fn(f) => &f.sig.name,
            Self::ExternFn(sig) => &sig.name,
            Self::Test(t) => &t.name,
            Self::Law(l) => &l.name,
            Self::Use(u) => &u.name,
            Self::Global(g) => &g.name,
            Self::Const(c) => &c.name,
            Self::Flags(f) => &f.name,
        }
    }

    pub fn kind_name(&self) -> &'static str {
        match self {
            Self::Unit(u) if u.is_must => "must_unit",
            Self::Unit(_) => "unit",
            Self::TypeAlias(_) => "type_alias",
            Self::Record(r) if r.is_must => "must_record",
            Self::Record(_) => "record",
            Self::Choice(c) if c.is_must => "must_choice",
            Self::Choice(_) => "choice",
            Self::Flags(_) => "flags",
            Self::Fn(_) => "fn",
            Self::ExternFn(_) => "extern_fn",
            Self::Test(_) => "test",
            Self::Law(_) => "law",
            Self::Use(_) => "use",
            Self::Global(g) if g.is_thread_local => "thread_local_var",
            Self::Global(_) => "global_var",
            Self::Const(_) => "const",
        }
    }

    pub fn namespace(&self) -> &'static str {
        match self {
            Self::Unit(_) | Self::TypeAlias(_) | Self::Record(_) | Self::Choice(_) | Self::Flags(_) => "type",
            Self::Fn(_) | Self::ExternFn(_) | Self::Global(_) | Self::Const(_) => "value",
            Self::Test(_) => "test",
            Self::Law(_) => "law",
            Self::Use(_) => "use",
        }
    }

    /// Declared visibility; tests and laws are always public.
    #[must_use]
    pub fn visibility(&self) -> Visibility {
        match self {
            Self::Unit(u) => u.visibility,
            Self::TypeAlias(t) => t.visibility,
            Self::Record(r) => r.visibility,
            Self::Choice(c) => c.visibility,
            Self::Fn(f) => f.sig.visibility,
            Self::ExternFn(sig) => sig.visibility,
            Self::Test(_) | Self::Law(_) => Visibility::Public,
            Self::Use(_) => Visibility::Private,
            Self::Global(g) => g.visibility,
            Self::Const(c) => c.visibility,
            Self::Flags(f) => f.visibility,
        }
    }

    /// Logical namespace segments (`["bank", "core"]`); empty for top-level items.
    #[must_use]
    pub fn namespace_path(&self) -> &[String] {
        match self {
            Self::Unit(u) => &u.namespace,
            Self::TypeAlias(t) => &t.namespace,
            Self::Record(r) => &r.namespace,
            Self::Choice(c) => &c.namespace,
            Self::Fn(f) => &f.sig.namespace,
            Self::ExternFn(sig) => &sig.namespace,
            Self::Test(t) => &t.namespace,
            Self::Law(l) => &l.namespace,
            Self::Use(u) => &u.namespace,
            Self::Global(g) => &g.namespace,
            Self::Const(c) => &c.namespace,
            Self::Flags(f) => &f.namespace,
        }
    }

    /// `a::b::name` for namespaced items, the plain name at top level.
    #[must_use]
    pub fn qualified_name(&self) -> String {
        qualify(self.namespace_path(), self.name())
    }

    /// Places the item in `namespace` with `visibility` (the parser's block/prefix scope).
    pub fn set_scope(&mut self, namespace: &[String], visibility: Visibility) {
        let (ns, vis) = match self {
            Self::Unit(u) => (&mut u.namespace, Some(&mut u.visibility)),
            Self::TypeAlias(t) => (&mut t.namespace, Some(&mut t.visibility)),
            Self::Record(r) => (&mut r.namespace, Some(&mut r.visibility)),
            Self::Choice(c) => (&mut c.namespace, Some(&mut c.visibility)),
            Self::Fn(f) => (&mut f.sig.namespace, Some(&mut f.sig.visibility)),
            Self::ExternFn(sig) => (&mut sig.namespace, Some(&mut sig.visibility)),
            Self::Test(t) => (&mut t.namespace, None),
            Self::Law(l) => (&mut l.namespace, None),
            Self::Use(u) => (&mut u.namespace, None),
            Self::Global(g) => (&mut g.namespace, Some(&mut g.visibility)),
            Self::Const(c) => (&mut c.namespace, Some(&mut c.visibility)),
            Self::Flags(f) => (&mut f.namespace, Some(&mut f.visibility)),
        };
        namespace.clone_into(ns);
        if let Some(vis) = vis {
            *vis = visibility;
        }
    }

    pub fn span(&self) -> Span {
        match self {
            Self::Unit(u) => u.span,
            Self::TypeAlias(t) => t.span,
            Self::Record(r) => r.span,
            Self::Choice(c) => c.span,
            Self::Fn(f) => f.sig.span,
            Self::ExternFn(sig) => sig.span,
            Self::Test(t) => t.span,
            Self::Law(l) => l.span,
            Self::Use(u) => u.span,
            Self::Global(g) => g.span,
            Self::Const(c) => c.span,
            Self::Flags(f) => f.span,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct UnitDecl {
    pub name: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub type_params: Vec<String>,
    /// True for linear `must unit` declarations (`must unit USD: Decimal<2>`).
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub is_must: bool,
    /// True for derived unit declarations (`unit Velocity = Meters / Seconds`).
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub is_derived: bool,
    /// True for affine unit declarations (`affine unit Celsius: Float64 delta DeltaCelsius`).
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub is_affine: bool,
    pub base: TypeExpr,
    /// Delta unit type for `affine unit ... delta DeltaType`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub delta: Option<TypeExpr>,
    /// Logical namespace path (`namespace a.b ... end`); empty at top level.
    #[serde(default)]
    pub namespace: Vec<String>,
    #[serde(default)]
    pub visibility: Visibility,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Field {
    pub name: String,
    pub ty: TypeExpr,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub is_private: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub is_ghost: bool,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct RecordDecl {
    pub name: String,
    pub is_must: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")] pub is_compact: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")] pub is_c_layout: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")] pub is_gpu_layout: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")] pub align: Option<u32>,
    #[serde(default)] pub type_params: Vec<String>,
    pub fields: Vec<Field>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")] pub invariants: Vec<(Expr, Span)>,
    #[serde(default)] pub namespace: Vec<String>,
    #[serde(default)] pub visibility: Visibility,
    pub span: Span,
}

impl RecordDecl {
    /// Canonical modifier prefix before the record name (e.g. `"must c_layout align(16) record"`).
    #[must_use]
    pub fn keyword_prefix(&self) -> String {
        let mut parts: Vec<String> = Vec::new();
        if self.is_must { parts.push("must".to_string()); }
        if self.is_compact { parts.push("compact".to_string()); }
        if self.is_c_layout { parts.push("c_layout".to_string()); }
        if self.is_gpu_layout { parts.push("gpu_layout".to_string()); }
        if let Some(n) = self.align { parts.push(format!("align({n})")); }
        parts.push("record".to_string());
        parts.join(" ")
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ChoiceVariant {
    pub name: String,
    pub fields: Vec<Field>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ChoiceDecl {
    pub name: String,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")] pub is_must: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")] pub is_ghost: bool,
    #[serde(default)] pub type_params: Vec<String>,
    pub variants: Vec<ChoiceVariant>,
    #[serde(default)] pub namespace: Vec<String>,
    #[serde(default)] pub visibility: Visibility,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct FnSig {
    pub name: String,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")] pub is_unsafe: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")] pub is_ghost: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")] pub gpu_stage: Option<GpuStage>,
    #[serde(default, skip_serializing_if = "Option::is_none")] pub link_name: Option<String>,
    #[serde(default)] pub type_params: Vec<String>,
    pub params: Vec<Param>,
    pub ret: TypeExpr,
    pub effects: EffectSet,
    #[serde(default)] pub namespace: Vec<String>,
    #[serde(default)] pub visibility: Visibility,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct FnDecl {
    pub sig: FnSig,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub export_name: Option<String>,
    pub contracts: Vec<ContractClause>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub guarantees: Vec<GuaranteeClause>,
    pub body: Vec<Stmt>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub target_overrides: Vec<TargetOverride>,
}

/// A short pattern is interpreted only within the scrutinee's choice.
#[must_use]
pub fn matches_variant(owner: &str, variant: &str, pattern: &str) -> bool {
    if variant == pattern { return true; }
    let Some((prefix, leaf)) = variant.rsplit_once("::") else { return false };
    prefix == owner && (pattern == leaf || owner.rsplit_once("::")
        .is_some_and(|(ns, _)| pattern == format!("{ns}::{leaf}")))
}

/// Joins a namespace path and a symbol name with `::`.
#[must_use]
pub fn qualify(namespace: &[String], name: &str) -> String {
    if namespace.is_empty() {
        name.to_string()
    } else {
        format!("{}::{name}", namespace.join("::"))
    }
}

/// A named test: a parameterless body checked like a function returning `Unit`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct TestDecl {
    pub name: String,
    pub effects: EffectSet,
    pub body: Vec<Stmt>,
    /// Logical namespace path (`namespace a.b ... end`); empty at top level.
    #[serde(default)]
    pub namespace: Vec<String>,
    pub span: Span,
}

impl TestDecl {
    /// The test as a zero-parameter function returning `Unit` with the test's effects.
    #[must_use]
    pub fn as_fn(&self) -> FnDecl {
        FnDecl {
            sig: FnSig {
                name: self.name.clone(),
                type_params: Vec::new(),
                params: Vec::new(),
                ret: TypeExpr::unit(),
                effects: self.effects.clone(),
                namespace: self.namespace.clone(),
                is_unsafe: false,
                is_ghost: false,
                gpu_stage: None, link_name: None,
                visibility: Visibility::Public,
                span: self.span,
            },
            contracts: Vec::new(),
            guarantees: Vec::new(),
            export_name: None,
            body: self.body.clone(),
            target_overrides: Vec::new(),
        }
    }
}

/// One clause of a `law`, in source order; a `let` is visible to every later clause.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum LawClause {
    /// `requires e`: an assumption (the law says nothing about inputs violating it).
    Requires(Expr, Span),
    /// `let name [: T] = e`: a named intermediate value.
    Let { name: String, ty: Option<TypeExpr>, value: Expr, span: Span },
    /// `ensures e`: a property that must hold.
    Ensures(Expr, Span),
}

/// How a `law` is discharged (`proof ...`; `auto` when omitted).
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub enum LawProof {
    /// Proved automatically (`sal emit lean --prove`: the emitted kernel-only tactic).
    #[default]
    Auto,
    /// Proved by the named theorem of a companion Lean file.
    Lean(String),
    /// Only property-tested (`sal test`); never reported as proved.
    Tested,
}

/// `law name(params) [requires e | let x = e | ensures e]... [proof ...] end`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct LawDecl {
    pub name: String,
    /// Read-only parameters (the law holds for all values of them).
    pub params: Vec<Param>,
    pub clauses: Vec<LawClause>,
    #[serde(default)]
    pub proof: LawProof,
    /// Logical namespace path (`namespace a.b ... end`); empty at top level.
    #[serde(default)]
    pub namespace: Vec<String>,
    pub span: Span,
}

impl LawDecl {
    /// The law as a pure function returning `Bool`, for checking: each `let` stays a `let`,
    /// each `requires` / `ensures` clause `i` becomes a `Bool`-typed `let __law_clause_<i>`, and
    /// the body returns `true`.
    #[must_use]
    pub fn as_check_fn(&self) -> FnDecl {
        let bool_ty = TypeExpr::Named("Bool".to_string());
        let mut body: Vec<Stmt> = Vec::with_capacity(self.clauses.len() + 1);
        for (i, clause) in self.clauses.iter().enumerate() {
            body.push(match clause {
                LawClause::Requires(e, span) | LawClause::Ensures(e, span) => Stmt::Let {
                    mutable: false,
                    is_take: false,
                    name: format!("__law_clause_{i}"),
                    ty: Some(bool_ty.clone()),
                    value: e.clone(),
                    span: *span,
                },
                LawClause::Let { name, ty, value, span } => {
                    Stmt::Let { mutable: false, is_take: false, name: name.clone(), ty: ty.clone(), value: value.clone(), span: *span }
                }
            });
        }
        body.push(Stmt::Return { value: Some(Expr::BoolLit(true, self.span)), span: self.span });
        FnDecl {
            sig: FnSig {
                name: self.name.clone(),
                type_params: Vec::new(),
                params: self.params.clone(),
                ret: bool_ty,
                effects: EffectSet::none(),
                namespace: self.namespace.clone(),
                is_unsafe: false,
                is_ghost: false,
                gpu_stage: None, link_name: None,
                visibility: Visibility::Public,
                span: self.span,
            },
            contracts: Vec::new(),
            guarantees: Vec::new(),
            export_name: None,
            body,
            target_overrides: Vec::new(),
        }
    }
}

/// `use stdlib::crypto` (open namespace) or `use stdlib::json as json` (prefix alias).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct UseDecl {
    /// Logical namespace path (`namespace a.b ... end`); empty at top level.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub namespace: Vec<String>,
    /// Target namespace segments (`["stdlib", "json"]`).
    pub path: Vec<String>,
    /// Optional short prefix alias (`Some("json")` for `use stdlib::json as json`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub alias: Option<String>,
    /// Stable display name (`"stdlib::crypto"` or `"stdlib::json as json"`).
    #[serde(default)]
    pub name: String,
    pub span: Span,
}

impl UseDecl {
    /// Constructs a `UseDecl` with its canonical display name.
    #[must_use]
    pub fn new(path: Vec<String>, alias: Option<String>, span: Span) -> Self {
        let joined = path.join("::");
        let name = match &alias {
            Some(short) => format!("{joined} as {short}"),
            None => joined,
        };
        Self { namespace: Vec::new(), path, alias, name, span }
    }
}

/// `[public|private] type Name[<params>] = Base [where pred]`: a named type / refined bounded integer alias.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct TypeAliasDecl {
    #[serde(default)] pub visibility: Visibility,
    #[serde(default)] pub namespace: Vec<String>,
    pub name: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")] pub type_params: Vec<String>,
    pub base: TypeExpr,
    #[serde(default, skip_serializing_if = "Option::is_none")] pub predicate: Option<Expr>,
    pub span: Span,
}
