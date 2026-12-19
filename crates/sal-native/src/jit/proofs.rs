//! Cranelift JIT / AOT consumer of the shared `SAL-MIR` proof seam ([`sal_mir::elide`]):
//! `sal run --proofs <facts>` and plain (non-`--release`) `sal build --proofs <facts>`.
//!
//! With `--proofs`, the module is resolved for [`TargetId::Native`], every fully proved contract
//! clause is dropped by [`elide_proved_for_target`] (fail-closed: exact target-resolved `FIR`
//! hash, exported `requires` kept, `Certified` facts only unless `--elide=smt`), the result is
//! lowered to native `SAL-MIR` exactly like a plain build (direct ownership and scope releases
//! included), and [`link_proved`] certifies nodes of *that very module* right before Cranelift
//! lowering. Certified nodes are keyed by address, so nothing rebuilds a body after the link.
//! Each lowering helper asks [`FnLowerer::clif_proved`] / [`FnLowerer::clif_proved_stmt`] and,
//! for a certified site, emits:
//!
//! * `AddOverflow` / `SubOverflow` / `MulOverflow` / `NegOverflow`: a raw `iadd` / `isub` /
//!   `imul` / `ineg` with no overflow test and no trap block ([`FnLowerer::clif_raw_arith`]);
//! * `DivZero` / `DivOverflow` / `RemZero` / `RemOverflow`: `sdiv` / `udiv` / `srem` / `urem`
//!   without the matching `b == 0` / `MIN / -1` guard;
//! * `ShiftCount` / `RotateCount`: no count compare;
//! * `ArrayBounds` / `SliceBounds` / `CastOverflow`: an unchecked element address or conversion;
//! * `Contract`: the certified `TrapIf` is not emitted at all ([`FnLowerer::clif_checked_stmt`]).
//!
//! Without `--proofs` none of this runs: plain `sal run` / `sal build` lower exactly as before,
//! against an empty [`ProvedNodes`].

use super::builtins::BuiltinCache;
use super::driver::{ClifTargetMode, declare_mir, mir_error, mir_signature, native_mir};
use super::lower::{FnLowerer, LowerEnv, lower_function};
use super::{CompiledModule, JitBuildState, JitError};
use cranelift_codegen::ir::{InstBuilder, Value};
use cranelift_codegen::settings;
use cranelift_frontend::FunctionBuilderContext;
use cranelift_module::Module as ClifModule;
use cranelift_object::{ObjectBuilder, ObjectModule};
use sal_core::TargetId;
use sal_core::ast::{BinOp, Module};
use sal_core::numeric::IntWidth;
use sal_mir::elide::{ElisionReport, PlainLowering, ProvedNodes, elide_proved_for_target, link_proved};
use sal_mir::facts::ProvedFacts;
use sal_mir::fir::SiteKind;
use sal_mir::mir::{EntryExports, MirError, MirExpr, MirLinkage, MirModule, MirStmt, MirType, SiteNode, TRAP_CONTRACT, lower_module_to_mir};
use std::collections::{BTreeMap, BTreeSet};
use std::time::Instant;

/// `--proofs` input of a Cranelift build: HMAC-verified facts and whether `--elide=smt` also
/// admits two-solver SMT facts.
#[derive(Debug, Clone, Copy)]
pub struct ClifProofs<'a> {
    pub facts: &'a ProvedFacts,
    pub allow_smt: bool,
}

/// What `--proofs` elided in one Cranelift build.
#[derive(Debug, Clone, Default)]
pub struct ClifProofReport {
    /// Dropped contract clauses, and why facts were ignored (stale `FIR` hashes, ...).
    pub contracts: ElisionReport,
    /// One line per function with certified body checks (or why none are).
    pub body: Vec<String>,
    /// Number of certified executable-`SAL-MIR` check nodes.
    pub certified_nodes: usize,
}

/// Native `SAL-MIR` of a `--proofs` build with its certified nodes.
pub(crate) struct ProvedMir {
    pub mir: MirModule,
    pub proved: ProvedNodes,
    pub report: ClifProofReport,
    /// Functions no host may call directly: internal ones (`f$proved` clones, non-`--entry`
    /// functions) may have lost a `requires` check their SAL callers prove.
    pub hidden: BTreeSet<String>,
}

// @sace-calls elide_proved_for_target
// @sace-calls lower_module_to_mir
// @sace-calls native_mir
// @sace-calls link_proved
/// Elide, lower and link `sal_mod` for a Cranelift `--proofs` build (see the module docs).
pub(crate) fn clif_proved_mir(sal_mod: &Module, entries: Option<&[&str]>, proofs: ClifProofs<'_>) -> Result<ProvedMir, MirError> {
    let resolved = sal_core::resolve_module_for_target_cow(sal_mod, TargetId::Native);
    let el = elide_proved_for_target(&resolved, TargetId::Native, proofs.facts, entries, proofs.allow_smt);
    let mut mir = native_mir(lower_module_to_mir(&el.module, entries)?)?;
    let link = link_proved(&mut mir, &el, entries, &mut PlainLowering)?;
    let exported = entries.map(|roots| EntryExports::from_entries(roots, mir.functions.iter().map(|f| f.name.as_str())));
    let hidden = mir.functions.iter()
        .filter(|f| f.linkage == MirLinkage::Internal || exported.as_ref().is_some_and(|x| x.fn_is_internal(&f.name)))
        .map(|f| f.name.clone())
        .collect();
    let report = ClifProofReport { contracts: el.report, body: link.lines, certified_nodes: link.nodes.len() };
    Ok(ProvedMir { mir, proved: link.nodes, report, hidden })
}

// @sace-calls compile_mir_entries
// @sace-calls clif_proved_mir
// @sace-calls prepare
// @sace-calls finish
/// [`super::compile_module_native_entries`] (`entries: None`: every function) with the checks
/// `proofs` certify left out (`sal run --proofs`); `proofs: None` is exactly the plain build.
/// With proofs, only exported functions stay callable (see [`ProvedMir::hidden`]).
///
/// # Errors
///
/// Returns [`JitError`] if lowering, linking or compiling the module fails.
pub fn compile_module_native_with_proofs(sal_mod: &Module, entries: Option<&[&str]>, proofs: Option<ClifProofs<'_>>) -> Result<(CompiledModule, ClifProofReport), JitError> {
    let Some(proofs) = proofs else {
        return super::compile_mir_entries(sal_mod, entries).map(|c| (c, ClifProofReport::default()));
    };
    let start = Instant::now();
    let p = clif_proved_mir(sal_mod, entries, proofs).map_err(mir_error)?;
    let mut state = JitBuildState::prepare(p.mir)?;
    state.proved = p.proved;
    let mut compiled = state.finish(start)?;
    compiled.exports.retain(|name, _| !p.hidden.contains(name));
    Ok((compiled, p.report))
}

// @sace-calls clif_proved_mir
/// What `proofs` elide in a Cranelift build of `sal_mod` for `entries`, without compiling it.
///
/// # Errors
///
/// Returns [`JitError`] if lowering or linking the module fails.
pub fn proved_report_native(sal_mod: &Module, entries: Option<&[&str]>, proofs: ClifProofs<'_>) -> Result<ClifProofReport, JitError> {
    clif_proved_mir(sal_mod, entries, proofs).map(|p| p.report).map_err(mir_error)
}

// @sace-calls clif_proved_mir
// @sace-calls declare_mir
// @sace-calls mir_signature
// @sace-calls lower_function
/// The AOT-mode CLIF text of every function of the Cranelift build of `sal_mod` by `SAL-MIR`
/// name, with `proofs` (or plain): lets tests count the trap blocks certified sites drop. Not a
/// build path.
///
/// # Errors
///
/// Returns [`JitError`] if lowering the module fails.
#[doc(hidden)]
pub fn proved_clif_text(sal_mod: &Module, entries: Option<&[&str]>, proofs: Option<ClifProofs<'_>>) -> Result<BTreeMap<String, String>, JitError> {
    let (mir, proved) = match proofs {
        Some(p) => clif_proved_mir(sal_mod, entries, p).map(|p| (p.mir, p.proved)),
        None => {
            let resolved = sal_core::resolve_module_for_target_cow(sal_mod, TargetId::Native);
            lower_module_to_mir(&resolved, entries).and_then(native_mir).map(|m| (m, ProvedNodes::new()))
        }
    }
    .map_err(mir_error)?;
    let isa = cranelift_native::builder().map_err(|e| JitError::Isa(e.to_string()))?;
    let isa = isa.finish(settings::Flags::new(settings::builder())).map_err(|e| JitError::Isa(e.to_string()))?;
    let (frontend_config, ptr_ty) = (isa.frontend_config(), isa.pointer_type());
    let builder = ObjectBuilder::new(isa, "sal_proved_clif", cranelift_module::default_libcall_names())
        .map_err(|e| JitError::Module(e.to_string()))?;
    let mut obj = ObjectModule::new(builder);
    let declared = declare_mir(&mut obj, &mir, ptr_ty, |_| true)?;
    let callables = crate::plan::linkage::CallableIndex::new(&mir);
    let recursive = crate::plan::linkage::mir_recursive_fns(&mir);
    let mode = ClifTargetMode::Aot;
    let env = LowerEnv { mir: &mir, callables: &callables, func_ids: &declared.func_ids, ptr_ty, frontend_config, mode, recursive: &recursive, proved: &proved, sites: None };
    let mut cache = BuiltinCache::new(mode.data_linkage());
    let mut fn_ctx = FunctionBuilderContext::new();
    let mut out = BTreeMap::new();
    for f in &mir.functions {
        let mut ctx = obj.make_context();
        ctx.func.signature = mir_signature(obj.make_signature(), &f.params, &f.ret, false, ptr_ty);
        lower_function(&mut ctx.func, &mut fn_ctx, &mut obj, &env, &mut cache, f)?;
        out.insert(f.name.clone(), ctx.func.display().to_string());
    }
    Ok(out)
}

impl<M: ClifModule> FnLowerer<'_, '_, '_, M> {
    /// `true` when the `kind` check of expression `e` is certified (`--proofs`).
    pub(super) fn clif_proved(&self, e: &MirExpr, kind: SiteKind) -> bool {
        self.env.proved.contains_key(&(SiteNode { addr: std::ptr::from_ref(e).addr(), stmt: false }, kind))
    }

    /// `true` when the `kind` check of statement `s` (`arraySet` / `TrapIf`) is certified.
    pub(super) fn clif_proved_stmt(&self, s: &MirStmt, kind: SiteKind) -> bool {
        self.env.proved.contains_key(&(SiteNode { addr: std::ptr::from_ref(s).addr(), stmt: true }, kind))
    }

    /// The raw two's-complement `l op r` of a `+ - *` whose overflow check is certified
    /// (`no_ovf`), else `None` (the checked lowering runs). A 128-bit `*` keeps its checked
    /// two-limb product: Cranelift has no portable raw `i128` multiply.
    pub(super) fn clif_raw_arith(&mut self, op: BinOp, w: IntWidth, (l, r): (Value, Value), no_ovf: bool) -> Option<Value> {
        if !no_ovf {
            return None;
        }
        Some(match op {
            BinOp::Add => self.b.ins().iadd(l, r),
            BinOp::Sub => self.b.ins().isub(l, r),
            BinOp::Mul if w.bit_width() < 128 => self.b.ins().imul(l, r),
            _ => return None,
        })
    }

    // @sace-calls clif_proved_stmt
    // @sace-calls lower_array_set
    /// `arraySet` (bounds check skipped when certified) and `TrapIf` (a certified `Contract`
    /// check, with its condition, is not emitted; every other trap check always is).
    pub(super) fn clif_checked_stmt(&mut self, stmt: &MirStmt) -> Result<(), JitError> {
        match stmt {
            MirStmt::ArraySet { place, index, value } => {
                let kind = if matches!(place.ty, MirType::Slice(_)) { SiteKind::SliceBounds } else { SiteKind::ArrayBounds };
                let proved = self.clif_proved_stmt(stmt, kind);
                self.lower_array_set(place, index, value, proved)
            }
            MirStmt::TrapIf { code: TRAP_CONTRACT, .. } if self.clif_proved_stmt(stmt, SiteKind::Contract) => Ok(()),
            MirStmt::TrapIf { cond, code } => {
                let c = self.scalar(cond)?;
                self.trap_if(c, *code);
                Ok(())
            }
            _ => self.err("expected `arraySet` or a trap check"),
        }
    }
}
