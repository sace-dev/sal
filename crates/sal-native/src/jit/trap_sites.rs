//! Located Cranelift JIT traps (SAL audit #10): SAL source line / column and the failing
//! clause, expression, field, cast or index of a runtime trap.
//!
//! [`compile_module_native_located`] (every plain JIT build) lowers with the `-g` statement
//! spans of [`sal_mir::debug_map`] and carries them across the native step, exactly like
//! `sal build -g` does for LLVM: the `SAL-MIR` it compiles is the one a plain build compiles.
//! While lowering, [`FnSites`] tracks the statement and the innermost expression being lowered;
//! each trap check with a span gets a site id and its own cold trap block calling
//! `sal_rt_set_trap_site(code, id)`, so the non-trapping path is unchanged. AOT lowering never
//! registers a site (its trap blocks and objects are byte-identical), and `--proofs` builds,
//! the `sal test` runner and law harnesses keep unlocated traps.

use super::driver::{ClifTargetMode, mir_error, native_mir};
use super::lower::{BAIL, FnLowerer, LowerEnv};
use super::{CompiledModule, JitBuildState, JitError};
use cranelift_codegen::ir::{InstBuilder, TrapCode, Value, types};
use cranelift_module::Module as ClifModule;
use sal_core::ast::Module;
use sal_mir::debug_map::{DebugSources, MirDebugMap, carry_spans, lower_module_to_mir_debug};
use sal_mir::mir::{MirError, MirExpr, MirFunction, MirStmt, lower_module_to_mir};
use sal_mir::trap_site::{FnTrapSites, RequiresSpans, TrapSiteInfo};
use std::collections::BTreeMap;
use std::sync::{Mutex, PoisonError};
use std::time::Instant;

/// JIT runtime symbol of a located trap (see `crate::runtime::sal_rt_set_trap_site`).
pub(super) const SET_TRAP_SITE: &str = "sal_rt_set_trap_site";

/// Statement spans of the module a JIT build lowers, and the trap sites it registers.
pub(crate) struct JitSiteTable {
    map: MirDebugMap,
    requires: RequiresSpans,
    sites: Mutex<Vec<TrapSiteInfo>>,
}

impl JitSiteTable {
    /// Register `site`: its `1`-based id (`0` once ids run out, an unlocated trap).
    fn register(&self, site: TrapSiteInfo) -> u32 {
        let mut sites = self.sites.lock().unwrap_or_else(PoisonError::into_inner);
        sites.push(site);
        u32::try_from(sites.len()).unwrap_or(0)
    }

    /// Every registered site, by id - 1.
    pub(super) fn into_sites(self) -> Vec<TrapSiteInfo> {
        self.sites.into_inner().unwrap_or_else(PoisonError::into_inner)
    }
}

/// Located-trap state of one function being lowered (empty unless a JIT build has spans).
#[derive(Default)]
pub(crate) struct FnSites<'a> {
    index: Option<FnTrapSites<'a>>,
    /// Addresses of the innermost located statement and expression being lowered (`0`: none).
    stmt: usize,
    expr: usize,
    /// Site id of each `(code, statement, expression)` check already registered.
    ids: BTreeMap<(u8, usize, usize), u32>,
}

impl<'a> FnSites<'a> {
    // @sace-calls new
    /// The state of `f` (JIT builds with a site table only).
    pub(crate) fn new(env: &LowerEnv<'a>, f: &'a MirFunction) -> Self {
        let table = env.sites.filter(|_| env.mode == ClifTargetMode::Jit);
        Self { index: table.map(|t| FnTrapSites::new(f, &t.map, &t.requires)), ..Self::default() }
    }

    // @sace-calls knows
    /// Enter `stmt` (when it has a span); returns the state [`Self::leave_stmt`] restores.
    pub(crate) fn enter_stmt(&mut self, stmt: &MirStmt) -> (usize, usize) {
        let prev = (self.stmt, self.expr);
        if self.index.as_ref().is_some_and(|i| i.knows(stmt)) {
            (self.stmt, self.expr) = (std::ptr::from_ref(stmt).addr(), 0);
        }
        prev
    }

    pub(crate) fn leave_stmt(&mut self, prev: (usize, usize)) {
        (self.stmt, self.expr) = prev;
    }

    /// Enter expression `e`; returns the expression [`Self::leave_expr`] restores.
    pub(crate) fn enter_expr(&mut self, e: &MirExpr) -> usize {
        let prev = self.expr;
        if self.index.is_some() {
            self.expr = std::ptr::from_ref(e).addr();
        }
        prev
    }

    pub(crate) fn leave_expr(&mut self, prev: usize) {
        self.expr = prev;
    }
}

/// Cranelift trap code reported by an AOT hardware trap for a `TRAP_*` code.
fn clif_trap_code(code: u8) -> TrapCode {
    match code {
        sal_mir::mir::TRAP_DIV_ZERO => TrapCode::INTEGER_DIVISION_BY_ZERO,
        sal_mir::mir::TRAP_CAST => TrapCode::BAD_CONVERSION_TO_INTEGER,
        sal_mir::mir::TRAP_BOUNDS => TrapCode::HEAP_OUT_OF_BOUNDS,
        sal_mir::mir::TRAP_CONTRACT => TrapCode::user(4).unwrap_or(TrapCode::INTEGER_OVERFLOW),
        sal_mir::mir::TRAP_ASSERT => TrapCode::user(6).unwrap_or(TrapCode::INTEGER_OVERFLOW),
        _ => TrapCode::INTEGER_OVERFLOW,
    }
}

impl<M: ClifModule> FnLowerer<'_, '_, '_, M> {
    // @sace-calls site
    // @sace-calls register
    /// Site id of a `code` check emitted now: `0` (the shared, unlocated trap block) in AOT
    /// mode, for the JIT bail exit, and without a span.
    pub(crate) fn clif_trap_site(&mut self, code: u8) -> u32 {
        let (Some(table), Some(index)) = (self.env.sites, self.sites.index.as_ref()) else { return 0 };
        if code == BAIL || self.sites.stmt == 0 {
            return 0;
        }
        let key = (code, self.sites.stmt, self.sites.expr);
        if let Some(&id) = self.sites.ids.get(&key) {
            return id;
        }
        let Some(site) = index.site(code, key.1, key.2) else { return 0 };
        let id = table.register(site);
        self.sites.ids.insert(key, id);
        id
    }

    // @sace-calls import
    // @sace-calls lower_err
    /// `sal_rt_set_trap_site(code, site)` (registered with the JIT, never an AOT import).
    fn clif_set_trap_site(&mut self, code: Value, site: Value) -> Result<(), JitError> {
        let id = self.cache.import(self.module, SET_TRAP_SITE, &[types::I64, types::I64], types::I64).map_err(|m| self.lower_err(m))?;
        let fref = self.module.declare_func_in_func(id, self.b.func);
        self.b.ins().call(fref, &[code, site]);
        Ok(())
    }

    // @sace-calls clif_trap_code
    // @sace-calls clif_set_trap_site
    // @sace-calls rt
    // @sace-calls zero_of
    // @sace-calls ret_abi
    /// Fill every trap block used by this function: an AOT hardware trap, or (JIT) the sticky
    /// error flag (with its site, in a cold block of its own, for a located check) plus an
    /// immediate zero return.
    pub(crate) fn clif_finish_trap_blocks(&mut self) -> Result<(), JitError> {
        let blocks = std::mem::take(&mut self.trap_blocks);
        for ((code, site), block) in blocks {
            self.b.switch_to_block(block);
            match self.env.mode {
                ClifTargetMode::Aot => {
                    self.b.ins().trap(clif_trap_code(code));
                }
                ClifTargetMode::Jit => {
                    if code != BAIL {
                        let code = self.b.ins().iconst(types::I64, i64::from(code));
                        if site == 0 {
                            self.rt("sal_rt_set_trap", &[code])?;
                        } else {
                            self.b.set_cold_block(block);
                            let site = self.b.ins().iconst(types::I64, i64::from(site));
                            self.clif_set_trap_site(code, site)?;
                        }
                    }
                    let zero = self.zero_of(self.ret_abi());
                    self.b.ins().return_(&[zero]);
                }
            }
        }
        Ok(())
    }
}

impl CompiledModule {
    /// The trap sites of this module (a located trap's id is its index + 1).
    #[must_use]
    pub fn trap_sites(&self) -> &[TrapSiteInfo] {
        &self.trap_sites
    }

    // @sace-calls from_u8
    // @sace-calls describe
    /// `JitError::RuntimeTrap` message of a `TRAP_*` `code` trap at site `site` (`0`: none): the
    /// `TrapCode` short name, located when the site is known.
    pub(super) fn trap_message(&self, code: u8, site: u32) -> String {
        let fault = sal_mir::trap::TrapCode::from_u8(code).map_or("trap", sal_mir::trap::TrapCode::short_name);
        let found = usize::try_from(site).ok().and_then(|s| s.checked_sub(1)).and_then(|i| self.trap_sites.get(i));
        found.map_or_else(|| fault.to_string(), |s| s.describe(fault))
    }
}

// @sace-calls lower_module_to_mir_debug
// @sace-calls carry_spans
// @sace-calls native_mir
// @sace-calls collect
// @sace-calls prepare
// @sace-calls finish
// @sace-calls lower_module_to_mir
// @sace-calls mir_error
/// JIT-compile `sal_mod` (tree-shaken to `entries`) with located runtime traps; `sources` maps
/// the joined source lines to files (`DebugSources::default()`: bare `line L:C`). The compiled
/// code is that of the plain build plus one cold block per located check.
///
/// # Errors
/// Returns [`JitError`] if lowering or compiling the module fails.
pub fn compile_module_native_located(sal_mod: &Module, entries: Option<&[&str]>, sources: &DebugSources) -> Result<CompiledModule, JitError> {
    let start = Instant::now();
    let sal_mod = sal_core::resolve_module_for_target_cow(sal_mod, sal_core::TargetId::Native);
    let Ok((mut mir, mut map)) = lower_module_to_mir_debug(&sal_mod, entries, sources) else {
        let mir = lower_module_to_mir(&sal_mod, entries).and_then(native_mir).map_err(mir_error)?;
        return JitBuildState::prepare(mir)?.finish(start);
    };
    let native = |m: &mut sal_mir::mir::MirModule| -> Result<(), MirError> {
        *m = native_mir(std::mem::take(m))?;
        Ok(())
    };
    carry_spans(&mut mir, &mut map, native).map_err(mir_error)?;
    let requires = RequiresSpans::collect(&sal_mod, sources);
    let mut state = JitBuildState::prepare(mir)?;
    state.sites = Some(JitSiteTable { map, requires, sites: Mutex::new(Vec::new()) });
    state.finish(start)
}
