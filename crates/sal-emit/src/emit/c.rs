//! Zero-alloc C11 emitter (and `--header` public header) printed directly from `SAL-MIR`:
//! [`lower_for_emit`] + [`gate_mir`] under [`C_FEATURES`], then records / choices in lexical
//! dependency order (over [`topo_type_order`]), `unit` typedefs, extern declarations and
//! prototypes, and (unless `--header`) every function body; structural-hash helpers are
//! attached from [`mir_hash_use`]. Namespaced functions and types use the `sal_ns_…` ABI of the
//! AOT objects; externs keep their bare C names, and a foreign extern keeps its exact `--header`
//! prototype, called through a marshaling `sal_ffi_` shim (`c_ffi`). Every construct C11 cannot
//! lower soundly fails closed.

#[path = "c_conv.rs"]
mod c_conv;

#[path = "c_ctrl.rs"]
mod c_ctrl;

#[path = "c_expr.rs"]
mod c_expr;

#[path = "c_export.rs"]
mod c_export;

#[path = "c_ffi.rs"]
mod c_ffi;

#[path = "c_fn.rs"]
mod c_fn;

#[path = "c_ops.rs"]
mod c_ops;

#[path = "c_proved.rs"]
mod c_proved;

#[path = "c_runtime.rs"]
mod c_runtime;

#[path = "c_secret.rs"]
mod c_secret;

use super::EmitError;
use super::common::unsupported;
use super::mir_common::{MirTargetFeatures, gate_mir, lower_for_emit, mir_hash_use, topo_type_order};
use super::p112::{C_DEC_HASH, HashUse, attach_hash_helpers};
use super::p112_views::check_module_view_places;
use sal_core::ast::Module;
use sal_core::targets::TargetId;
use sal_mir::mir::{MirFunction, MirModule, MirType};
use c_fn::{emit_fn, param_list};
use c_secret::c_secret_gate;
use c_ops::{TARGET, c_decl, c_ident, c_name, c_type};
use c_runtime::{CUses, emit_c_preamble};
use sal_mir::elide::ProvedNodes;
pub use c_proved::emit_c_with_proofs;
use std::fmt::Write as _;

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct CEmitOptions {
    pub emit_header: bool,
    pub fault_flag: bool,
}

/// The ABI a C translation unit exports, which its `--header` (same flags) always declares.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum CAbi {
    /// The native object ABI when the module needs it (foreign externs, `edit` or aggregate
    /// views), else the standalone C ABI.
    #[default]
    Auto,
    /// `--abi=native`: always the native object ABI, so the header also matches `sal build`.
    Native,
}

/// A record / variant member: an erased `Unit` member is one byte (C11 has no `void` member;
/// `Result<Unit, E>` / `Option<Unit>` hold one), or the header's `int64_t` slot when choices
/// follow the native object layout.
// @sace-calls c_decl
fn member_decl(ty: &MirType, name: &str, uses: &mut CUses) -> Result<String, EmitError> {
    match ty {
        MirType::Unit if uses.native_tags => Ok(format!("int64_t {name}")),
        MirType::Unit => Ok(format!("uint8_t {name}")),
        _ => c_decl(ty, name, uses),
    }
}

/// `typedef`s of every record and choice in [`type_order`], then the erased `unit` aliases.
// @sace-calls member_decl
// @sace-calls topo_type_order
// @sace-calls c_name
// @sace-calls c_ident
// @sace-calls c_decl
// @sace-calls c_type
fn emit_types(mir: &MirModule, uses: &mut CUses, out: &mut String) -> Result<(), EmitError> {
    for (name, is_choice) in topo_type_order(mir, TARGET)? {
        let cname = c_name(name);
        if let Some(r) = mir.records.get(name).filter(|_| !is_choice) {
            out.push_str("typedef struct {\n");
            if r.fields.is_empty() {
                out.push_str("    uint8_t _empty;\n");
            }
            for f in &r.fields {
                let _ = writeln!(out, "    {};", member_decl(&f.ty, &c_ident(&f.name), uses)?);
            }
            let _ = writeln!(out, "}} {cname};\n");
            continue;
        }
        let Some(c) = mir.choices.get(name) else { continue };
        // C enum storage is implementation-defined. Native choices (and every choice of a
        // module calling foreign externs) store exactly the MIR tag width, even inside arrays
        // and nested records.
        let payload = c.variants.iter().any(|v| !v.fields.is_empty());
        let suffix = if payload { "_Tag" } else { "" };
        if uses.native_tags {
            let _ = writeln!(out, "typedef uint{}_t {cname}{suffix};\nenum {{", c.tag_bytes * 8);
        } else {
            out.push_str("typedef enum {\n");
        }
        for v in &c.variants {
            let variant = c_name(v.name.rsplit("::").next().unwrap_or(&v.name));
            if payload {
                let _ = writeln!(out, "    {cname}_TAG_{variant} = {},", v.tag);
            } else {
                let _ = writeln!(out, "    {cname}_{variant},");
            }
        }
        if uses.native_tags {
            out.push_str("};\n");
        } else {
            let _ = writeln!(out, "}} {cname}{suffix};");
        }
        if !payload {
            out.push('\n');
            continue;
        }
        let _ = writeln!(out, "\ntypedef struct {{\n    {cname}_Tag tag;\n    union {{");
        for v in c.variants.iter().filter(|v| !v.fields.is_empty()) {
            out.push_str("        struct {\n");
            for f in &v.fields {
                let _ = writeln!(out, "            {};", member_decl(&f.ty, &c_ident(&f.name), uses)?);
            }
            let _ = writeln!(out, "        }} {};", c_name(v.name.rsplit("::").next().unwrap_or(&v.name)));
        }
        let _ = writeln!(out, "    }} data;\n}} {cname};\n");
    }
    for (name, ty) in &mir.units {
        let _ = writeln!(out, "typedef {} {}; /* compile-time unit erased */", c_type(ty, uses)?, c_name(name));
    }
    Ok(())
}

/// The `--header` text: includes, the `SalDecimal` / view typedefs and fault flag it needs,
/// then `body` (types and prototypes).
fn header(body: &str, types_end: usize, uses: &CUses, opts: CEmitOptions) -> String {
    let mut hdr = String::with_capacity(body.len() + 256);
    hdr.push_str("/* Generated by SAL Stage 0 — C11 public header */\n#pragma once\n#include <stdint.h>\n#include <stdbool.h>\n\n");
    if uses.uses_decimal {
        hdr.push_str(
            "__extension__ typedef __int128 sal_i128;\n\
             __extension__ typedef unsigned __int128 sal_u128;\n\
             typedef struct { sal_i128 mantissa; uint8_t scale; } SalDecimal;\n\n",
        );
    }
    // Aggregate view pointers refer to the element typedefs.
    let (types, prototypes) = body.split_at(types_end);
    hdr.push_str(types);
    if uses.native_header {
        hdr.push_str("/* Native ABI (`sal build` objects and `sal emit c` with the same flags): pass views by address; set list = 0 for array storage. */\n");
    } else {
        hdr.push_str("/* C ABI of `sal emit c` (emit with `--abi=native` to link `sal build` objects). */\n");
    }
    for typedef in &uses.slice_typedefs {
        hdr.push_str(typedef);
        hdr.push('\n');
    }
    if opts.fault_flag {
        hdr.push_str("extern int sal_fault;\nextern int sal_fault_code;\n\n");
    }
    hdr.push_str(prototypes);
    hdr
}

/// The C11 source (or header) of a gated `SAL-MIR` module.
// @sace-calls emit_types
// @sace-calls mir_hash_use
// @sace-calls signature
// @sace-calls c_name
// @sace-calls header
// @sace-calls emit_fn
// @sace-calls emit_c_preamble
// @sace-calls needs_native_header
// @sace-calls emit_extern_prototypes
// @sace-calls is_shimmed
// @sace-calls c_secret_gate
// @sace-calls check_export
// @sace-calls is_internal
// @sace-calls needs_wrapper
// @sace-calls emit_wrapper
// @sace-calls fn_storage
// @sace-calls fn_symbol
fn emit_mir(mir: &MirModule, opts: CEmitOptions, abi: CAbi, proved: ProvedNodes) -> Result<String, EmitError> {
    // One ABI for the header and the body it describes, never chosen differently per output.
    let native = abi == CAbi::Native || c_ffi::needs_native_header(mir);
    let native_header = opts.emit_header && native;
    let native_tags = native || mir.externs.iter().any(|e| c_ffi::is_shimmed(&e.name));
    let mut uses = CUses { native_header, native_tags, fault_flag: opts.fault_flag, proved, ..CUses::default() };
    let mut body = String::new();
    emit_types(mir, &mut uses, &mut body)?;
    let types_end = body.len();
    // `sal_rt_dec_hash` follows the typedefs, once `SalDecimal` is in the preamble.
    if !opts.emit_header && mir_hash_use(mir).dec {
        uses.uses_decimal = true;
        body.push_str(C_DEC_HASH);
    }
    c_ffi::emit_extern_prototypes(mir, &mut uses, &mut body)?;
    let mut fns: Vec<&MirFunction> = mir.functions.iter().collect();
    fns.sort_by(|a, b| a.name.cmp(&b.name));
    for f in &fns {
        c_secret_gate(mir, f)?;
        c_export::check_export(f)?;
        if opts.emit_header && c_export::is_internal(f) {
            continue;
        }
        if !opts.emit_header && c_export::needs_wrapper(f, native) {
            uses.wrapped.insert(f.name.clone());
        }
        let (ret, params) = signature(&f.params, &f.ret, false, &mut uses)?;
        let _ = writeln!(body, "{}{ret} {}({params});", uses.fn_storage(f), uses.fn_symbol(&f.name));
    }
    if opts.emit_header {
        return Ok(header(&body, types_end, &uses, opts));
    }
    body.push('\n');
    for f in &fns {
        emit_fn(mir, f, &mut uses, &mut body)?;
    }
    let wrapped: Vec<&MirFunction> = fns.into_iter().filter(|f| uses.wrapped.contains(&f.name)).collect();
    for f in wrapped {
        c_export::emit_wrapper(f, native, &mut uses, &mut body)?;
    }
    let mut out = String::with_capacity(body.len() + 512);
    emit_c_preamble(&mut out, &uses);
    out.push_str(&body);
    Ok(out)
}

/// Emit `module` as C11 (`emit::emit_c_with_options` / `emit::emit_module` dispatch here).
// @sace-calls emit_c_with_abi
pub fn emit_c_from_module(module: &Module, opts: CEmitOptions) -> Result<String, EmitError> {
    emit_c_with_abi(module, opts, CAbi::Auto)
}

/// Emit `module` as C11 source (or its `--header`) exporting `abi` (`sal emit c --abi=native`).
///
/// # Errors
/// [`EmitError::Unsupported`] when the module uses a construct C11 cannot soundly lower.
// @sace-calls lower_c
// @sace-calls finish_c
pub fn emit_c_with_abi(module: &Module, opts: CEmitOptions, abi: CAbi) -> Result<String, EmitError> {
    let module = sal_core::resolve_module_for_target_cow(module, TargetId::C11);
    let mir = lower_c(&module)?;
    finish_c(&mir, opts, abi, ProvedNodes::new())
}

/// The executable `SAL-MIR` of a C11-resolved `module` (views checked first).
// @sace-calls check_module_view_places
// @sace-calls lower_for_emit
fn lower_c(module: &Module) -> Result<MirModule, EmitError> {
    check_module_view_places(module, TARGET)?;
    lower_for_emit(module, TARGET).map_err(|e| {
        let EmitError::Unsupported { ref construct, .. } = e;
        if construct.contains("cyclic value aggregate layout") {
            unsupported(TARGET, "cyclic type")
        } else {
            e
        }
    })
}

/// Gates `mir` and prints it, dropping the runtime checks of the certified `proved` nodes.
// @sace-calls from_target
// @sace-calls gate_mir
// @sace-calls emit_mir
// @sace-calls mir_hash_use
// @sace-calls attach_hash_helpers
fn finish_c(mir: &MirModule, opts: CEmitOptions, abi: CAbi, proved: ProvedNodes) -> Result<String, EmitError> {
    let features = MirTargetFeatures {
        allow_slice_agg: opts.emit_header,
        allow_str_slice: opts.emit_header,
        ..MirTargetFeatures::from_target(TargetId::C11)
    };
    gate_mir(mir, TARGET, &features)?;
    let code = emit_mir(mir, opts, abi, proved)?;
    let hash = mir_hash_use(mir);
    Ok(attach_hash_helpers(TARGET, code, HashUse { mix: hash.mix && !opts.emit_header, ..hash }))
}

/// Native SAL functions return aggregates via a trailing destination
/// pointer. Scalar Bool and SAL Unit results occupy a full register.
// @sace-calls param_list
// @sace-calls c_decl
// @sace-calls c_type
fn signature(params: &[sal_mir::mir::MirParam], ret: &MirType, external: bool, uses: &mut CUses) -> Result<(String, String), EmitError> {
    let mut args = param_list(params, uses)?;
    let result = if uses.native_header && ret.is_aggregate() {
        if params.is_empty() {
            args.clear();
        } else {
            args.push_str(", ");
        }
        let dst = if matches!(ret, MirType::Array(..)) { "(*restrict)" } else { "*restrict" };
        let decl = c_decl(ret, dst, uses)?;
        args.push_str(&decl);
        "int64_t".to_string()
    } else if uses.native_header && *ret == MirType::Bool {
        "int64_t".to_string()
    } else if external && *ret == MirType::Unit {
        "void".to_string()
    } else {
        c_type(ret, uses)?
    };
    Ok((result, args))
}
