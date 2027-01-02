#![forbid(unsafe_code)]
//! Core language-agnostic, zero-I/O frontend for SAL (Symbol-Addressed Language).

pub use ast::{ConstDecl, GlobalDecl, GpuStage, TargetOverride, TypeAliasDecl};
pub use checker::target_overrides::{
    TARGET_OVERRIDE_SPEC_SEP, expand_module_target_overrides_for_spec,
    expand_module_target_overrides_for_spec_cow, module_has_target_overrides, qualify_idempotent,
    resolve_module_for_target, resolve_module_for_target_cow, select_target_body,
    target_override_base_name, target_override_spec_name,
};

pub mod ast;
pub mod builtins;
pub mod checker;
pub mod contract;
pub mod lexer;
pub mod numeric;
pub mod parallel;
pub mod parser;
pub mod symbols;
pub mod targets;

pub use ast::{
    BinOp, ChoiceDecl, ChoiceVariant, ContractClause, EffectSet, Expr, FiberArm, FiberKind, FiberStmt, FiberWait, Field, FnDecl, FnParamType, FnSig, FnTypeContracts,
    Item, LawClause, LawDecl, LawProof, MatchArm, Module, Param, ParamMode, Pattern, RecordDecl, Span, Stmt,
    TestDecl, TypeBinOp, TypeExpr, UnaryOp, UnitDecl, UseDecl, Visibility, qualify,
};
pub use builtins::{BUILTIN_SPECS, BuiltinSpec, lookup_builtin};
pub use checker::targets::{
    CapabilityTier, ModuleTargetReport, SymbolTargetReport, TargetCompat, TargetId,
    TargetIncompatibilityReason, analyze_module_targets,
};
pub use checker::{
    CheckError, Diagnostic, check_module, check_module_native, check_module_native_owned, check_symbol_against,
    collect_use_ref_candidates, expand_item_uses, expand_uses_in_files, expand_uses_in_files_owned, expand_uses_in_module,
};
pub use contract::{
    ResourceFacts, SymbolContract, SymbolRef, SymbolRefKind, extract_contract,
    extract_module_contracts, extract_refs,
};
pub use lexer::{LexError, Token, TokenKind, tokenize};
pub use numeric::{
    ArithError, DEC_MAX_COEFF, DEC_MAX_DIGITS, DEC_MAX_SCALE, Decimal128, IntWidth,
};
pub use targets::{PROFILES, TargetProfile};
pub use parser::{ParseError, parse_item, parse_module, pretty_print_item, pretty_print_module};
