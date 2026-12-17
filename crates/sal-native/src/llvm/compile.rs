//! External `clang` driver: compiles emitted LLVM IR text into a native relocatable object
//! (`-O3` for `--release`, `-Oz -ffunction-sections -fdata-sections` for `--size`). Large
//! modules shard functions across parallel `clang` workers and partial-link via `ld -r`.

use super::{
    LlvmArtifact, LlvmError, LlvmOptLevel, ModState, debug::ll_finish_module, debug::push_trap_stub,
    emit_ir_proved, escape_bytes, ffi_call, func, global, inline, linkage,
    param_list, range, ret_sig_llvm,
};
use crate::aot::run_tool_capture;
use sal_mir::mir::{MirFunction, MirLinkage, MirModule, mangle_symbol};
use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::ffi::OsStr;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

static SCRATCH_SEQ: AtomicU64 = AtomicU64::new(0);

/// `clang` driver names probed on `PATH`, modern versions before the generic name and legacy versions.
const CLANG_NAMES: &[&str] = &[
    "clang-23", "clang-22", "clang-21", "clang-20", "clang", "clang-19", "clang-18", "clang-17",
    "clang-16", "clang-15",
];

/// Newest `<root>/<entry>/<rel>` that exists (toolchain directories sorted by numeric version).
fn bundled_clang(root: &Path, rel: &str) -> Option<PathBuf> {
    let mut dirs: Vec<PathBuf> = fs::read_dir(root).ok()?.filter_map(|e| e.ok().map(|e| e.path())).collect();
    dirs.sort_by_cached_key(|dir| {
        let name = dir.file_name().unwrap_or_default().to_string_lossy();
        let version: Vec<u64> = name.split(|c: char| !c.is_ascii_digit()).filter_map(|n| n.parse().ok()).collect();
        (version, dir.clone())
    });
    dirs.into_iter().rev().map(|d| d.join(rel)).find(|c| c.is_file())
}

/// Locate a `clang` able to compile LLVM IR.
///
/// Prefer pinned toolchains to system drivers so builds share the same optimizer.
#[must_use]
pub fn find_clang() -> Option<PathBuf> {
    if let Some(path) = env::var_os("SAL_CLANG").map(PathBuf::from).filter(|p| p.is_file()) {
        return Some(path);
    }
    if let Some(exe) = env::current_exe().ok().and_then(|p| p.parent().map(Path::to_owned)) {
        for rel in ["llvm/bin/clang", "../llvm/bin/clang"] {
            let path = exe.join(rel);
            if path.is_file() {
                return Some(path);
            }
        }
    }
    let home = env::var_os("HOME").map(PathBuf::from);
    if let Some(root) = &home {
        for rel in [".sal/toolchains", ".elan/toolchains"] {
            if let Some(path) = bundled_clang(&root.join(rel), "bin/clang") {
                return Some(path);
            }
        }
    }
    let dirs: Vec<PathBuf> = env::var_os("PATH").map(|p| env::split_paths(&p).collect()).unwrap_or_default();
    for name in CLANG_NAMES {
        if let Some(found) = dirs.iter().map(|d| d.join(name)).find(|c| c.is_file()) {
            return Some(found);
        }
    }
    bundled_clang(&home?.join(".local"), "usr/bin/clang")
}

fn io_err(what: &str, path: &Path, e: &std::io::Error) -> LlvmError {
    LlvmError::Io(format!("{what} `{}`: {e}", path.display()))
}

// @sace-calls run_tool_capture
/// Compile one `.ll` file to one `.o` object with `clang`.
fn compile_one_ll(
    clang: &Path,
    opt: LlvmOptLevel,
    debug: bool,
    ll_path: &Path,
    obj_path: &Path,
) -> Result<(), LlvmError> {
    let base = ["-x", "ir", "-c", opt.clang_flag(), "-fPIC", "-Wno-override-module"];
    let mut args: Vec<&OsStr> = base.iter().map(OsStr::new).collect();
    if cfg!(target_os = "linux") {
        args.push(OsStr::new("-fno-semantic-interposition"));
    }
    if debug {
        args.push(OsStr::new("-g"));
    }
    if opt == LlvmOptLevel::Oz {
        args.extend([OsStr::new("-ffunction-sections"), OsStr::new("-fdata-sections")]);
    }
    args.extend([ll_path.as_os_str(), OsStr::new("-o"), obj_path.as_os_str()]);
    let compile = |flags: &[&OsStr]| run_tool_capture(clang.as_os_str(), flags);
    if opt == LlvmOptLevel::O3 {
        let mut tuned = args.clone();
        let mut mllvm: Vec<&str> = vec!["-unroll-max-upperbound=32"];
        if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
            mllvm.extend(["-disable-lsr", "-x86-cmov-converter=false"]);
        }
        for flag in mllvm {
            tuned.extend([OsStr::new("-mllvm"), OsStr::new(flag)]);
        }
        match compile(&tuned) {
            Err(e) if ["unroll-max-upperbound", "disable-lsr", "x86-cmov-converter"].iter().any(|key| e.to_string().contains(key)) => {}
            result => return result.map(|_| ()).map_err(|e| LlvmError::Tool(e.to_string())),
        }
    }
    compile(&args).map(|_| ()).map_err(|e| LlvmError::Tool(e.to_string()))
}

// @sace-calls emit_function
// @sace-calls ll_declare_extern
// @sace-calls push_trap_stub
// @sace-calls ll_finish_module
// @sace-calls emit_const_blobs
// @sace-calls param_list
// @sace-calls ret_sig_llvm
// @sace-calls global
// @sace-calls mangle_symbol
// @sace-calls reaches_itself
/// Emit one LLVM IR codegen unit covering `shard_fns`, declaring cross-shard SAL functions.
fn emit_ir_shard(
    mir: &MirModule,
    opt: LlvmOptLevel,
    fn_ranges: &range::RangeEnv,
    list_slices: bool,
    graph: &inline::LlCallGraph<'_>,
    checked: &BTreeSet<&str>,
    shard_fns: &[&MirFunction],
) -> Result<String, LlvmError> {
    let mut st = ModState {
        unroll_fast_loops: opt == LlvmOptLevel::O3,
        list_slices,
        ..ModState::default()
    };
    for ext in &mir.externs {
        ffi_call::ll_declare_extern(mir, &mut st, ext);
    }
    let local_names: BTreeSet<&str> = shard_fns.iter().map(|f| f.name.as_str()).collect();
    for &f in shard_fns {
        if checked.contains(f.name.as_str()) {
            st.slice_bodies.insert(f.name.clone(), format!(".sal.body.{}", mangle_symbol(&f.name)));
        }
    }
    let mut bodies = String::new();
    for &f in shard_fns {
        let attrs = func::LlFnAttrs {
            internal: false,
            inline: "",
            checked: checked.contains(f.name.as_str()),
            recursive: graph.reaches_itself(&f.name),
            total: false,
        };
        bodies.push_str(&func::emit_function(mir, &mut st, f, attrs, fn_ranges)?);
        bodies.push('\n');
    }
    let mut out = String::from("; SAL-MIR -> LLVM IR shard\nsource_filename = \"sal\"\n\n");
    for (bytes, idx) in &st.strings {
        let _ = writeln!(out, "@.sal.str.{idx} = private unnamed_addr constant [{} x i8] c\"{}\", align 1", bytes.len(), escape_bytes(bytes));
    }
    st.emit_const_blobs(&mut out);
    out.push('\n');
    out.push_str(&bodies);
    // Declare cross-shard SAL functions (unused declarations are ignored by LLVM).
    let mut xdecls = BTreeMap::new();
    for f in &mir.functions {
        if !local_names.contains(f.name.as_str()) {
            let sym = global(&mangle_symbol(&f.name));
            let ret = ret_sig_llvm(&f.ret, false);
            let params = param_list(mir, &f.params, &f.ret, false, false);
            xdecls.insert(sym.clone(), format!("declare {ret} {sym}({params}) #0"));
        }
    }
    for line in xdecls.values() {
        out.push_str(line);
        out.push('\n');
    }
    for line in st.decls.values() {
        out.push_str(line);
        out.push('\n');
    }
    out.push('\n');
    push_trap_stub(&mut out, &st);
    let size_attrs = if opt == LlvmOptLevel::Oz { " optsize minsize" } else { "" };
    let _ = writeln!(out, "\nattributes #0 = {{ nounwind{size_attrs} }}");
    out.push_str("!0 = !{!\"branch_weights\", i32 1, i32 2000}\n");
    for k in 1..=st.fast_loops {
        let (id, count) = (2 * k - 1, 2 * k);
        let _ = write!(out, "\n!{id} = distinct !{{!{id}, !{count}}}\n!{count} = !{{!\"llvm.loop.unroll.count\", i32 4}}");
    }
    if st.fast_loops > 0 { out.push('\n'); }
    ll_finish_module(&mut out, &mut st, mir);
    Ok(out)
}

// @sace-calls emit_ir_shard
// @sace-calls compile_one_ll
// @sace-calls run_tool_capture
// @sace-calls module_fn_ranges
// @sace-calls module_slices_lists
// @sace-calls ll_call_graph
// @sace-calls ll_reject_reserved_exports
// @sace-calls entry_needs_checks
/// Compile a large module in parallel codegen units via `clang -c` + `ld -r`.
fn compile_sharded(
    mir: &MirModule,
    opt: LlvmOptLevel,
    clang: &Path,
    dir: &Path,
) -> Result<Vec<u8>, LlvmError> {
    linkage::ll_reject_reserved_exports(mir, &|_| false)?;
    let fn_ranges = range::module_fn_ranges(mir);
    let list_slices = sal_mir::mir::module_slices_lists(mir);
    let graph = inline::ll_call_graph(mir);
    let checked: BTreeSet<&str> = mir
        .functions
        .iter()
        .filter(|f| crate::plan::entry::entry_needs_checks(f, crate::plan::entry::EntryTarget::Native))
        .map(|f| f.name.as_str())
        .collect();
    let workers = std::thread::available_parallelism()
        .map(std::num::NonZeroUsize::get)
        .unwrap_or(1)
        .min(mir.functions.len().div_ceil(64))
        .clamp(1, 16);
    let all_fns: Vec<&MirFunction> = mir.functions.iter().collect();
    let chunk_size = all_fns.len().div_ceil(workers);
    let shards: Vec<(usize, &[&MirFunction])> = all_fns.chunks(chunk_size).enumerate().collect();
    let results = sal_core::parallel::par_map(&shards, 2, |&(idx, chunk)| {
        let ir = emit_ir_shard(mir, opt, &fn_ranges, list_slices, &graph, &checked, chunk)?;
        let ll_path = dir.join(format!("shard_{idx}.ll"));
        let obj_path = dir.join(format!("shard_{idx}.o"));
        fs::write(&ll_path, &ir).map_err(|e| io_err("write LLVM shard", &ll_path, &e))?;
        compile_one_ll(clang, opt, false, &ll_path, &obj_path)?;
        Ok::<PathBuf, LlvmError>(obj_path)
    });
    let mut objs = Vec::with_capacity(results.len());
    for res in results {
        objs.push(res?);
    }
    let merged = dir.join("module.o");
    let mut ld_args: Vec<&OsStr> = Vec::with_capacity(objs.len() + 3);
    ld_args.push(OsStr::new("-r"));
    for obj in &objs {
        ld_args.push(obj.as_os_str());
    }
    ld_args.push(OsStr::new("-o"));
    ld_args.push(merged.as_os_str());
    run_tool_capture(OsStr::new("ld"), &ld_args).map_err(|e| LlvmError::Tool(e.to_string()))?;
    fs::read(&merged).map_err(|e| io_err("read merged object", &merged, &e))
}

// @sace-calls compile_mir_llvm_object_for_entries
/// Emit `mir` as LLVM IR and compile it with `clang` into a native relocatable object.
pub fn compile_mir_llvm_object(mir: &MirModule, opt: LlvmOptLevel) -> Result<LlvmArtifact, LlvmError> {
    compile_mir_llvm_object_for_entries(mir, opt, None, super::elide::ProofLink::default(), None)
}

// @sace-calls mangle_symbol
// @sace-calls emit_ir_proved
// @sace-calls compile_one_ll
// @sace-calls compile_sharded
/// Emit `mir` as LLVM IR (internalizing non-entry helpers when `entries` is `Some`, without the
/// checks `proof` certifies, marking its proved-total functions) and compile with `clang` (with `-g` when `dbg` is set).
pub(super) fn compile_mir_llvm_object_for_entries(
    mir: &MirModule,
    opt: LlvmOptLevel,
    entries: Option<&[&str]>,
    proof: super::elide::ProofLink,
    dbg: Option<super::debug::LlDebug>,
) -> Result<LlvmArtifact, LlvmError> {
    let start = Instant::now();
    let clang = find_clang().ok_or(LlvmError::ClangNotFound)?;
    let debug = dbg.is_some();
    let seq = SCRATCH_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = env::temp_dir().join(format!("sal_llvm_{}_{seq}", std::process::id()));
    fs::create_dir_all(&dir).map_err(|e| io_err("create scratch dir", &dir, &e))?;
    let can_shard = mir.functions.len() >= 128
        && entries.is_none()
        && !debug
        && proof.nodes.is_empty()
        && proof.total.is_empty()
        && mir.functions.iter().all(|f| f.linkage == MirLinkage::Export);
    let (ir, result) = if can_shard {
        let bytes = compile_sharded(mir, opt, &clang, &dir);
        (String::new(), bytes)
    } else {
        let ir = emit_ir_proved(mir, opt, entries, proof, dbg)?;
        let ll_path = dir.join("module.ll");
        let obj_path = dir.join("module.o");
        let res = fs::write(&ll_path, &ir)
            .map_err(|e| io_err("write LLVM IR", &ll_path, &e))
            .and_then(|()| compile_one_ll(&clang, opt, debug, &ll_path, &obj_path))
            .and_then(|()| fs::read(&obj_path).map_err(|e| io_err("read object", &obj_path, &e)));
        (ir, res)
    };
    let _ = fs::remove_dir_all(&dir);
    Ok(LlvmArtifact {
        object_bytes: result?,
        ir,
        target_triple: format!("{}-{} (clang `{}`)", env::consts::ARCH, env::consts::OS, clang.display()),
        compile_micros: start.elapsed().as_micros(),
        exports: mir
            .functions
            .iter()
            .map(|f| (f, mangle_symbol(&f.name)))
            .filter(|(f, sym)| f.linkage == MirLinkage::Export && entries.is_none_or(|roots| roots.iter().any(|&r| r == f.name || r == sym.as_str())))
            .map(|(_, sym)| sym)
            .collect(),
        opt,
    })
}
