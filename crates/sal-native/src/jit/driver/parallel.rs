//! Fused parallel Cranelift lowering + machine-code compilation for AOT modules.
//!
//! Pure-AOT functions (no runtime builtins, string/decimal literals, `Own` boxes, views,
//! `Drop`s, foreign FFI calls, or decimal frames) never mutate module declarations during
//! lowering: they only read `ModuleDeclarations` to emit `FuncRef`s (and optionally the
//! pre-declared `.sal.stack_floor` TLS data object). Those functions are lowered and compiled
//! in parallel across OS threads — reusing one `FunctionBuilderContext` and one Cranelift
//! `Context` per worker — and defined into the `ObjectModule` in exact source order.

use super::super::JitError;
use super::super::builtins::BuiltinCache;
use super::super::lower::{LowerEnv, lower_function};
use super::{ClifTargetMode, CompiledFn, Declared, compile_chunk, mir_signature};
use cranelift_codegen::Context;
use cranelift_codegen::control::ControlPlane;
use cranelift_codegen::ir::{Function, Signature, Type, UserFuncName};
use cranelift_codegen::isa::TargetIsa;
use cranelift_frontend::FunctionBuilderContext;
use cranelift_module::{
    DataDescription, DataId, FuncId, Linkage, Module as ClifModule, ModuleDeclarations,
    ModuleError, ModuleReloc, ModuleResult,
};
use sal_mir::mir::ffi_abi::is_foreign_extern;
use sal_mir::mir::{MirArg, MirDecFrame, MirExpr, MirExprKind, MirFunction, MirModule, MirStmt, MirType};
use std::num::NonZeroUsize;

/// Read-only view of already-declared Cranelift symbols, shared across worker threads.
struct ReadOnlyModule<'a> {
    isa: &'a dyn TargetIsa,
    decls: &'a ModuleDeclarations,
    stack_floor: Option<DataId>,
}

impl ClifModule for ReadOnlyModule<'_> {
    fn isa(&self) -> &dyn TargetIsa {
        self.isa
    }

    fn declarations(&self) -> &ModuleDeclarations {
        self.decls
    }

    fn declare_function(&mut self, name: &str, _linkage: Linkage, _signature: &Signature) -> ModuleResult<FuncId> {
        Err(ModuleError::IncompatibleDeclaration(format!("parallel AOT lowering cannot declare `{name}`")))
    }

    fn declare_anonymous_function(&mut self, _signature: &Signature) -> ModuleResult<FuncId> {
        Err(ModuleError::IncompatibleDeclaration("parallel AOT lowering cannot declare anonymous function".to_string()))
    }

    fn declare_data(&mut self, name: &str, _linkage: Linkage, _writable: bool, _tls: bool) -> ModuleResult<DataId> {
        if name == ".sal.stack_floor"
            && let Some(id) = self.stack_floor
        {
            return Ok(id);
        }
        Err(ModuleError::IncompatibleDeclaration(format!("parallel AOT lowering cannot declare data `{name}`")))
    }

    fn declare_anonymous_data(&mut self, _writable: bool, _tls: bool) -> ModuleResult<DataId> {
        Err(ModuleError::IncompatibleDeclaration("parallel AOT lowering cannot declare anonymous data".to_string()))
    }

    fn define_function_with_control_plane(
        &mut self,
        _func: FuncId,
        _ctx: &mut Context,
        _ctrl_plane: &mut ControlPlane,
    ) -> ModuleResult<()> {
        Err(ModuleError::IncompatibleDeclaration("parallel AOT lowering is read-only".to_string()))
    }

    fn define_function_bytes(
        &mut self,
        _func_id: FuncId,
        _alignment: u64,
        _bytes: &[u8],
        _relocs: &[ModuleReloc],
    ) -> ModuleResult<()> {
        Err(ModuleError::IncompatibleDeclaration("parallel AOT lowering is read-only".to_string()))
    }

    fn define_data(&mut self, _data_id: DataId, _data: &DataDescription) -> ModuleResult<()> {
        Err(ModuleError::IncompatibleDeclaration("parallel AOT lowering is read-only".to_string()))
    }
}

fn push_expr_children<'a>(e: &'a MirExpr, stack: &mut Vec<&'a MirExpr>) {
    match &e.kind {
        MirExprKind::Call { args, .. } => {
            for arg in args {
                if let MirArg::Value(v) = arg {
                    stack.push(v);
                }
            }
        }
        MirExprKind::Field { base: x, .. }
        | MirExprKind::Unary { operand: x, .. }
        | MirExprKind::Cast(x)
        | MirExprKind::BitCount(_, x) => stack.push(x),
        MirExprKind::Binary { lhs: a, rhs: b, .. }
        | MirExprKind::ArrayGet { array: a, index: b }
        | MirExprKind::Rotate { value: a, count: b, .. }
        | MirExprKind::Wrapping { lhs: a, rhs: b, .. } => {
            stack.push(a);
            stack.push(b);
        }
        MirExprKind::ArrayLit(elems) | MirExprKind::FloatMath { args: elems, .. } => stack.extend(elems),
        MirExprKind::Record { fields, .. } | MirExprKind::Variant { fields, .. } => {
            for (_, v) in fields {
                stack.push(v);
            }
        }
        _ => {}
    }
}

/// `true` iff `f` can be lowered in AOT mode using only [`ReadOnlyModule`] (no on-demand
/// runtime imports, string/decimal data literals, `Own` ops, views, `Drop`s, or foreign FFI).
// @sace-calls is_foreign_extern
// @sace-calls push_expr_children
fn fn_is_pure_aot(f: &MirFunction) -> bool {
    if f.dec_frame != MirDecFrame::Skip {
        return false;
    }
    let mut stmt_stack: Vec<&[MirStmt]> = vec![&f.body];
    let mut expr_stack: Vec<&MirExpr> = Vec::new();
    while let Some(stmts) = stmt_stack.pop() {
        for stmt in stmts {
            match stmt {
                MirStmt::Drop(_) => return false,
                MirStmt::Let { value: e, .. }
                | MirStmt::Assign { value: e, .. }
                | MirStmt::Expr(e)
                | MirStmt::TrapIf { cond: e, .. }
                | MirStmt::Return(Some(e)) => expr_stack.push(e),
                MirStmt::If { cond, then_body, else_body } => {
                    expr_stack.push(cond);
                    stmt_stack.push(then_body);
                    stmt_stack.push(else_body);
                }
                MirStmt::While { cond, body } => {
                    expr_stack.push(cond);
                    stmt_stack.push(body);
                }
                MirStmt::ForRange { start, end, body, .. } => {
                    expr_stack.push(start);
                    expr_stack.push(end);
                    stmt_stack.push(body);
                }
                MirStmt::Match { scrutinee, arms } => {
                    expr_stack.push(scrutinee);
                    for arm in arms {
                        stmt_stack.push(&arm.body);
                    }
                }
                MirStmt::ArraySet { index, value, .. } => {
                    expr_stack.push(index);
                    expr_stack.push(value);
                }
                MirStmt::Break | MirStmt::Continue | MirStmt::Return(None) => {}
            }
            while let Some(e) = expr_stack.pop() {
                if e.ty == MirType::Decimal {
                    return false;
                }
                match &e.kind {
                    MirExprKind::Str(_)
                    | MirExprKind::DecLit(_)
                    | MirExprKind::Runtime { .. }
                    | MirExprKind::OwnNew(_)
                    | MirExprKind::Unbox { .. }
                    | MirExprKind::DeepClone(_)
                    | MirExprKind::View { .. } => return false,
                    MirExprKind::Call { callee, .. } if is_foreign_extern(callee) => return false,
                    _ => push_expr_children(e, &mut expr_stack),
                }
            }
        }
    }
    true
}

// @sace-calls lower_function
// @sace-calls mir_signature
fn lower_and_compile_chunk(
    isa: &dyn TargetIsa,
    decls: &ModuleDeclarations,
    stack_floor: Option<DataId>,
    env: &LowerEnv<'_>,
    ptr_ty: Type,
    items: &[(usize, FuncId, &MirFunction)],
) -> Result<Vec<(usize, CompiledFn)>, JitError> {
    let mut ro = ReadOnlyModule { isa, decls, stack_floor };
    let mut cache = BuiltinCache::new(ClifTargetMode::Aot.data_linkage());
    let mut fn_ctx = FunctionBuilderContext::new();
    let mut ctx = Context::new();
    let mut ctrl = ControlPlane::default();
    let mut out = Vec::with_capacity(items.len());
    for &(idx, id, f) in items {
        ctx.clear();
        ctx.func.name = UserFuncName::user(0, id.as_u32());
        ctx.func.signature = mir_signature(ro.make_signature(), &f.params, &f.ret, false, ptr_ty);
        lower_function(&mut ctx.func, &mut fn_ctx, &mut ro, env, &mut cache, f)?;
        let _ = ctx
            .compile(isa, &mut ctrl)
            .map_err(|e| JitError::Module(format!("compile `{}`: {e:?}", f.name)))?;
        let Some(compiled) = ctx.compiled_code() else {
            return Err(JitError::Module(format!("compile `{}`: missing compiled code", f.name)));
        };
        let alignment = u64::from(compiled.buffer.alignment);
        let bytes = compiled.buffer.data().to_vec();
        let relocs = compiled
            .buffer
            .relocs()
            .iter()
            .map(|r| ModuleReloc::from_mach_reloc(r, &ctx.func, id))
            .collect();
        out.push((idx, CompiledFn { id, name: f.name.clone(), alignment, bytes, relocs }));
    }
    Ok(out)
}

// @sace-calls compile_chunk
fn compile_impure_parallel(
    isa: &dyn TargetIsa,
    items: Vec<(FuncId, String, Function)>,
    max_workers: usize,
) -> Result<Vec<CompiledFn>, JitError> {
    let workers = max_workers.min(items.len().div_ceil(4)).max(1);
    let chunk_size = items.len().div_ceil(workers);
    let mut iter = items.into_iter();
    let mut chunks = Vec::with_capacity(workers);
    loop {
        let chunk: Vec<_> = iter.by_ref().take(chunk_size).collect();
        if chunk.is_empty() {
            break;
        }
        chunks.push(chunk);
    }
    let compiled: Vec<Result<Vec<CompiledFn>, JitError>> = std::thread::scope(|scope| {
        let handles: Vec<_> = chunks.into_iter().map(|c| scope.spawn(move || compile_chunk(isa, c))).collect();
        handles
            .into_iter()
            .map(|h| h.join().unwrap_or_else(|_| Err(JitError::Module("Cranelift worker thread panicked".to_string()))))
            .collect()
    });
    let mut out = Vec::new();
    for chunk in compiled {
        out.extend(chunk?);
    }
    Ok(out)
}

fn define_compiled<M: ClifModule>(module: &mut M, item: &CompiledFn) -> Result<(), JitError> {
    module
        .define_function_bytes(item.id, item.alignment, &item.bytes, &item.relocs)
        .map_err(|e| JitError::Module(format!("define `{}`: {e:?}", item.name)))
}

/// Fused parallel lowering + compilation for large AOT modules. Returns `Ok(false)` when the
/// module is small or uses secrets / law hooks (falling back to the serial lowering path).
// @sace-calls compile_impure_parallel
// @sace-calls define_compiled
// @sace-calls fn_is_pure_aot
// @sace-calls lower_and_compile_chunk
// @sace-calls lower_function
// @sace-calls mir_signature
pub(super) fn define_mir_aot_parallel<M: ClifModule>(
    module: &mut M,
    mir: &MirModule,
    declared: &Declared,
    env: &LowerEnv<'_>,
    ptr_ty: Type,
) -> Result<bool, JitError> {
    if mir.functions.len() < 16
        || !mir.scrubs.fields.is_empty()
        || !mir.scrubs.fns.is_empty()
        || module.get_name("$sal_law_step").is_some()
    {
        return Ok(false);
    }
    let pure_flags = sal_core::parallel::par_map(&mir.functions, 64, fn_is_pure_aot);
    let pure_count = pure_flags.iter().filter(|&&p| p).count();
    if pure_count < 16 {
        return Ok(false);
    }
    let stack_floor = if env.recursive.is_empty() {
        None
    } else {
        Some(
            module
                .declare_data(".sal.stack_floor", Linkage::Local, true, true)
                .map_err(|e| JitError::Module(format!("declare `.sal.stack_floor`: {e}")))?,
        )
    };
    let mut pure_items: Vec<(usize, FuncId, &MirFunction)> = Vec::with_capacity(pure_count);
    let mut impure_indices: Vec<usize> = Vec::with_capacity(mir.functions.len() - pure_count);
    let mut impure_funcs: Vec<(FuncId, String, Function)> = Vec::with_capacity(mir.functions.len() - pure_count);
    let mut cache = BuiltinCache::new(ClifTargetMode::Aot.data_linkage());
    let mut fn_ctx = FunctionBuilderContext::new();
    for ((idx, f), is_pure) in mir.functions.iter().enumerate().zip(pure_flags) {
        let Some(&id) = declared.func_ids.get(&f.name) else {
            return Err(JitError::FunctionNotFound(f.name.clone()));
        };
        if is_pure {
            pure_items.push((idx, id, f));
        } else {
            let mut func = Function::with_name_signature(
                UserFuncName::user(0, id.as_u32()),
                mir_signature(module.make_signature(), &f.params, &f.ret, false, ptr_ty),
            );
            lower_function(&mut func, &mut fn_ctx, module, env, &mut cache, f)?;
            impure_indices.push(idx);
            impure_funcs.push((id, f.name.clone(), func));
        }
    }
    let max_workers = std::thread::available_parallelism().map(NonZeroUsize::get).unwrap_or(1).max(1);
    let pure_workers = max_workers.min(pure_items.len().div_ceil(4)).max(1);
    let pure_chunk = pure_items.len().div_ceil(pure_workers);
    let compiled_pure: Vec<Result<Vec<(usize, CompiledFn)>, JitError>> = {
        let isa = module.isa();
        let decls = module.declarations();
        std::thread::scope(|scope| {
            let handles: Vec<_> = pure_items
                .chunks(pure_chunk)
                .map(|chunk| scope.spawn(move || lower_and_compile_chunk(isa, decls, stack_floor, env, ptr_ty, chunk)))
                .collect();
            handles
                .into_iter()
                .map(|h| h.join().unwrap_or_else(|_| Err(JitError::Module("Cranelift worker thread panicked".to_string()))))
                .collect()
        })
    };
    if impure_funcs.is_empty() {
        for chunk in compiled_pure {
            for (_, item) in chunk? {
                define_compiled(module, &item)?;
            }
        }
        return Ok(true);
    }
    let mut ordered: Vec<Option<CompiledFn>> = (0..mir.functions.len()).map(|_| None).collect();
    for chunk in compiled_pure {
        for (idx, item) in chunk? {
            if let Some(slot) = ordered.get_mut(idx) {
                *slot = Some(item);
            }
        }
    }
    let compiled_impure = compile_impure_parallel(module.isa(), impure_funcs, max_workers)?;
    for (idx, item) in impure_indices.into_iter().zip(compiled_impure) {
        if let Some(slot) = ordered.get_mut(idx) {
            *slot = Some(item);
        }
    }
    for item in ordered.into_iter().flatten() {
        define_compiled(module, &item)?;
    }
    Ok(true)
}
