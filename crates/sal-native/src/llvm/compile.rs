//! External `clang` driver: compiles emitted LLVM IR text into a native relocatable object
//! (`-O3` for `--release`, `-Oz -ffunction-sections -fdata-sections` for `--size`).

use super::{LlvmArtifact, LlvmError, LlvmOptLevel, elide_body::ProvedNodes, emit_ir_proved};
use crate::aot::run_tool_capture;
use sal_mir::mir::MirModule;
use std::env;
use std::ffi::OsStr;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

static SCRATCH_SEQ: AtomicU64 = AtomicU64::new(0);

/// `clang` driver names probed on `PATH`, newest first.
const CLANG_NAMES: &[&str] = &[
    "clang", "clang-23", "clang-22", "clang-21", "clang-20", "clang-19", "clang-18", "clang-17",
    "clang-16", "clang-15",
];

/// Newest `<root>/<entry>/<rel>` that exists (toolchain directories sorted by name).
fn bundled_clang(root: &Path, rel: &str) -> Option<PathBuf> {
    let mut dirs: Vec<PathBuf> = fs::read_dir(root).ok()?.filter_map(|e| e.ok().map(|e| e.path())).collect();
    dirs.sort();
    dirs.into_iter().rev().map(|d| d.join(rel)).find(|c| c.is_file())
}

/// Locate a `clang` able to compile LLVM IR.
///
/// Search order: `$SAL_CLANG`; `clang` / `clang-NN` on `PATH`; then the full clang drivers
/// bundled with Lean (`~/.elan/toolchains/*/bin/clang`) and Swift (`~/.local/*/usr/bin/clang`).
#[must_use]
pub fn find_clang() -> Option<PathBuf> {
    if let Some(explicit) = env::var_os("SAL_CLANG").map(PathBuf::from) {
        return explicit.is_file().then_some(explicit);
    }
    let dirs: Vec<PathBuf> = env::var_os("PATH").map(|p| env::split_paths(&p).collect()).unwrap_or_default();
    for name in CLANG_NAMES {
        if let Some(found) = dirs.iter().map(|d| d.join(name)).find(|c| c.is_file()) {
            return Some(found);
        }
    }
    let home = PathBuf::from(env::var_os("HOME")?);
    bundled_clang(&home.join(".elan").join("toolchains"), "bin/clang")
        .or_else(|| bundled_clang(&home.join(".local"), "usr/bin/clang"))
}

fn io_err(what: &str, path: &Path, e: &std::io::Error) -> LlvmError {
    LlvmError::Io(format!("{what} `{}`: {e}", path.display()))
}

// @sace-calls compile_mir_llvm_object_for_entries
/// Emit `mir` as LLVM IR and compile it with `clang` into a native relocatable object.
pub fn compile_mir_llvm_object(mir: &MirModule, opt: LlvmOptLevel) -> Result<LlvmArtifact, LlvmError> {
    compile_mir_llvm_object_for_entries(mir, opt, None, ProvedNodes::new())
}

// @sace-calls mangle_symbol
// @sace-calls emit_ir_proved
/// Emit `mir` as LLVM IR (internalizing non-entry helpers when `entries` is `Some`, without the
/// checks of the `proved` nodes) and compile with `clang`.
pub(super) fn compile_mir_llvm_object_for_entries(
    mir: &MirModule,
    opt: LlvmOptLevel,
    entries: Option<&[&str]>,
    proved: ProvedNodes,
) -> Result<LlvmArtifact, LlvmError> {
    let start = Instant::now();
    let clang = find_clang().ok_or(LlvmError::ClangNotFound)?;
    let ir = emit_ir_proved(mir, opt, entries, proved)?;
    let seq = SCRATCH_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = env::temp_dir().join(format!("sal_llvm_{}_{seq}", std::process::id()));
    fs::create_dir_all(&dir).map_err(|e| io_err("create scratch dir", &dir, &e))?;
    let ll_path = dir.join("module.ll");
    let obj_path = dir.join("module.o");
    let result = fs::write(&ll_path, &ir)
        .map_err(|e| io_err("write LLVM IR", &ll_path, &e))
        .and_then(|()| {
            let base = ["-x", "ir", "-c", opt.clang_flag(), "-fPIC", "-Wno-override-module"];
            let mut args: Vec<&OsStr> = base.iter().map(OsStr::new).collect();
            if cfg!(target_os = "linux") {
                args.push(OsStr::new("-fno-semantic-interposition"));
            }
            if opt == LlvmOptLevel::Oz {
                args.extend([OsStr::new("-ffunction-sections"), OsStr::new("-fdata-sections")]);
            }
            args.extend([ll_path.as_os_str(), OsStr::new("-o"), obj_path.as_os_str()]);
            // On x86-64, late loop strength reduction can turn one shared
            // index into several serial counters and split subtract/cmov
            // pairs. Keep the middle-end's canonical induction variables.
            let compile = |flags: &[&OsStr]| run_tool_capture(clang.as_os_str(), flags);
            if cfg!(all(target_os = "linux", target_arch = "x86_64")) && opt == LlvmOptLevel::O3 {
                let mut tuned = args.clone();
                // Keep branchless selects branchless even on unpredictable loop inputs.
                for flag in ["-disable-lsr", "-x86-cmov-converter=false"] {
                    tuned.extend([OsStr::new("-mllvm"), OsStr::new(flag)]);
                }
                match compile(&tuned) {
                    // Retry without tuning if clang rejects either private option.
                    Err(e) if ["disable-lsr", "x86-cmov-converter"].iter().any(|key| e.to_string().contains(key)) => {}
                    result => return result.map_err(|e| LlvmError::Tool(e.to_string())),
                }
            }
            compile(&args).map_err(|e| LlvmError::Tool(e.to_string()))
        })
        .and_then(|_| fs::read(&obj_path).map_err(|e| io_err("read object", &obj_path, &e)));
    let _ = fs::remove_dir_all(&dir);
    Ok(LlvmArtifact {
        object_bytes: result?,
        ir,
        target_triple: format!("{}-{} (clang `{}`)", env::consts::ARCH, env::consts::OS, clang.display()),
        compile_micros: start.elapsed().as_micros(),
        exports: mir
            .functions
            .iter()
            .map(|f| (f, sal_mir::mir::mangle_symbol(&f.name)))
            .filter(|(f, sym)| entries.is_none_or(|roots| roots.iter().any(|&r| r == f.name || r == sym.as_str())))
            .map(|(_, sym)| sym)
            .collect(),
        opt,
    })
}
