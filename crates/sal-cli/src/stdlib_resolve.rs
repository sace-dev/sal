//! `--stdlib` discovery (every subcommand but `fmt`) and `sal build --link` / stdlib FFI archive
//! staging.
//!
//! `--stdlib=<dir>` names the stdlib root; a bare `--stdlib` tries `$SAL_STDLIB_DIR`, `./stdlib`,
//! `<exe_dir>/stdlib`, then `<exe_dir>/../share/sal/stdlib`. Every regular `.sal` file under the
//! root (recursively, never through a symbolic link) joins the projection, deduplicated against
//! the files named on the command line.
//!
//! Source provenance ([`provenance_errors`], P0-1): only files under the active root are stdlib
//! code. Any other file is user code: it may not add items to `namespace stdlib.*` while
//! `--stdlib` is active, and may declare an `extern function sal_std_*` only with the exact
//! signature of the audited stdlib this `sal` was built with ([`AUDITED_SOURCES`]).

use sal_core::ast::{FnSig, Item};
use sal_core::symbols::{STD_EXTERN_PREFIX, STD_NAMESPACE};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::OnceLock;
use std::{env, fs};

/// The active stdlib root (canonical), set once from the command line.
static STDLIB_DIR: OnceLock<PathBuf> = OnceLock::new();

/// Walk limits: a stdlib tree is small; anything bigger is a wrong `--stdlib` path.
const MAX_STDLIB_FILES: usize = 4096;

const MAX_STDLIB_DEPTH: usize = 16;

/// Whether `--stdlib` is active (commands then accept an empty path list).
pub(crate) fn active() -> bool {
    STDLIB_DIR.get().is_some()
}

/// A canonical stdlib root: `dir` must be an existing directory.
fn stdlib_root(dir: &Path, origin: &str) -> Result<PathBuf, String> {
    match fs::metadata(dir) {
        Ok(meta) if meta.is_dir() => dir.canonicalize().map_err(|e| format!("{origin} `{}`: {e}", dir.display())),
        Ok(_) => Err(format!("{origin} `{}` is not a directory", dir.display())),
        Err(e) => Err(format!("{origin} `{}`: {e}", dir.display())),
    }
}

// @sace-calls stdlib_root
/// Resolves a bare `--stdlib`: an explicit `$SAL_STDLIB_DIR` must exist; the other candidates
/// are tried in order.
fn discover_stdlib() -> Result<PathBuf, String> {
    if let Some(dir) = env::var_os("SAL_STDLIB_DIR").filter(|d| !d.is_empty()) {
        return stdlib_root(Path::new(&dir), "$SAL_STDLIB_DIR");
    }
    let mut candidates = vec![PathBuf::from("stdlib")];
    if let Some(exe_dir) = env::current_exe().ok().as_deref().and_then(Path::parent) {
        candidates.push(exe_dir.join("stdlib"));
        candidates.push(exe_dir.join("..").join("share").join("sal").join("stdlib"));
    }
    candidates.iter().find(|dir| dir.is_dir()).map_or_else(
        || {
            let tried: Vec<String> = candidates.iter().map(|d| d.display().to_string()).collect();
            Err(format!("`--stdlib`: no stdlib directory found (set $SAL_STDLIB_DIR or pass `--stdlib=<dir>`; tried {})", tried.join(", ")))
        },
        |dir| stdlib_root(dir, "`--stdlib`"),
    )
}

// @sace-calls discover_stdlib
// @sace-calls stdlib_root
/// Removes every `--stdlib` / `--stdlib=<dir>` from `args` and activates the resolved root (the
/// last explicit directory wins over a bare flag).
pub(crate) fn take_stdlib_flag(args: &mut Vec<String>) -> Result<(), String> {
    let (mut wanted, mut explicit) = (false, None);
    args.retain(|arg| {
        let dir = arg.strip_prefix("--stdlib=");
        if arg != "--stdlib" && dir.is_none() {
            return true;
        }
        wanted = true;
        explicit = dir.map(str::to_owned).or(explicit.take());
        false
    });
    if !wanted {
        return Ok(());
    }
    let root = match explicit {
        Some(dir) if dir.is_empty() => return Err("`--stdlib=` needs a directory".to_string()),
        Some(dir) => stdlib_root(Path::new(&dir), "`--stdlib`")?,
        None => discover_stdlib()?,
    };
    let _ = STDLIB_DIR.set(root);
    Ok(())
}

/// Every regular `.sal` file under `root` (canonical, sorted), skipping symbolic links.
fn stdlib_files(root: &Path) -> Result<BTreeSet<PathBuf>, String> {
    let mut files = BTreeSet::new();
    let mut pending = vec![(root.to_path_buf(), 0_usize)];
    while let Some((dir, depth)) = pending.pop() {
        let entries = fs::read_dir(&dir).map_err(|e| format!("stdlib `{}`: {e}", dir.display()))?;
        for entry in entries {
            let path = entry.map_err(|e| format!("stdlib `{}`: {e}", dir.display()))?.path();
            let meta = fs::symlink_metadata(&path).map_err(|e| format!("stdlib `{}`: {e}", path.display()))?;
            if meta.is_dir() && depth < MAX_STDLIB_DEPTH {
                pending.push((path, depth + 1));
            } else if meta.is_dir() {
                return Err(format!("stdlib `{}`: deeper than {MAX_STDLIB_DEPTH} directories", path.display()));
            } else if meta.is_file() && path.extension().is_some_and(|ext| ext == "sal") {
                files.insert(path.canonicalize().map_err(|e| format!("stdlib `{}`: {e}", path.display()))?);
                if files.len() > MAX_STDLIB_FILES {
                    return Err(format!("stdlib `{}`: more than {MAX_STDLIB_FILES} .sal files", root.display()));
                }
            }
        }
    }
    Ok(files)
}

// @sace-calls stdlib_files
/// Adds the active stdlib's files to the canonical input set `files` (a file also named on the
/// command line is kept once). No-op without `--stdlib`.
pub(crate) fn extend_with_stdlib(files: &mut BTreeSet<PathBuf>) -> Result<(), String> {
    let Some(root) = STDLIB_DIR.get() else { return Ok(()) };
    files.extend(stdlib_files(root)?);
    if files.is_empty() {
        return Err(format!("{}: no .sal files in the stdlib directory and no other input", root.display()));
    }
    Ok(())
}

/// Every repository stdlib source that declares `sal_std_*` externs, embedded at build time: the
/// only `sal_std_*` signatures a file outside the `--stdlib` tree may declare.
const AUDITED_SOURCES: [&str; 10] = [
    include_str!("../../../stdlib/crypto/compat.sal"),
    include_str!("../../../stdlib/crypto/ffi.sal"),
    include_str!("../../../stdlib/fs/fs.sal"),
    include_str!("../../../stdlib/http/ffi.sal"),
    include_str!("../../../stdlib/ipc/unix.sal"),
    include_str!("../../../stdlib/log/log.sal"),
    include_str!("../../../stdlib/os/os.sal"),
    include_str!("../../../stdlib/proc/proc.sal"),
    include_str!("../../../stdlib/sqlite/ffi.sal"),
    include_str!("../../../stdlib/time/time.sal"),
];

static AUDITED: OnceLock<BTreeSet<String>> = OnceLock::new();

/// An extern's whole signature as text: namespace, name, parameter modes and types, result and
/// effects (parameter names do not matter).
fn extern_key(sig: &FnSig) -> String {
    let params: Vec<String> = sig.params.iter().map(|p| format!("{} {}", p.mode, p.ty)).collect();
    let generics = sig.type_params.join(", ");
    format!("{}::{}<{generics}>({}) returns {} effects {}", sig.namespace.join("."), sig.name, params.join(", "), sig.ret, sig.effects)
}

/// A user file's `extern function` that uses a `sal_std_*` name.
fn std_extern(item: &Item) -> Option<&FnSig> {
    match item {
        Item::ExternFn(sig) if sig.name.contains(STD_EXTERN_PREFIX) => Some(sig),
        _ => None,
    }
}

// @sace-calls extern_key
// @sace-calls std_extern
/// The [`extern_key`]s of every `sal_std_*` extern in [`AUDITED_SOURCES`].
fn audited_externs() -> &'static BTreeSet<String> {
    AUDITED.get_or_init(|| {
        let modules = AUDITED_SOURCES.iter().filter_map(|src| sal_core::parse_module(src).ok());
        modules.flat_map(|m| m.items.iter().filter_map(std_extern).map(extern_key).collect::<Vec<_>>()).collect()
    })
}

// @sace-calls audited_externs
// @sace-calls extern_key
// @sace-calls std_extern
// @sace-calls active
/// Source provenance of one parsed input `file` (canonical path): empty for a file under the
/// active `--stdlib` root, else one error per item user code may not declare.
pub(crate) fn provenance_errors(file: &Path, module: &sal_core::Module) -> Vec<String> {
    if STDLIB_DIR.get().is_some_and(|root| file.starts_with(root)) {
        return Vec::new();
    }
    let shown = file.display();
    let mut errors = Vec::new();
    for item in &module.items {
        let name = item.qualified_name();
        if active() && item.namespace_path().first().is_some_and(|ns| ns == STD_NAMESPACE) {
            errors.push(format!("{shown}: [{name}] a file outside the `--stdlib` tree cannot declare items in `namespace stdlib.*`"));
        } else if std_extern(item).is_some_and(|sig| !audited_externs().contains(&extern_key(sig))) {
            errors.push(format!(
                "{shown}: [{name}] `extern function sal_std_*` outside the `--stdlib` tree must match an audited standard-library \
                 declaration exactly (namespace, parameters, result and effects)"
            ));
        }
    }
    errors
}

/// Splits `--link <lib_or_path>` / `--link=<lib_or_path>` out of `sal build` arguments. A value
/// with a path separator or an archive / object extension must be an existing regular file; any
/// other value is a library name for `-l<name>` (never a linker option).
pub(crate) fn split_link_flags(args: &[String]) -> Result<(Vec<String>, Vec<String>), ExitCode> {
    let (mut rest, mut links) = (Vec::new(), Vec::new());
    let mut iter = args.iter();
    while let Some(arg) = iter.next() {
        let value = match arg.strip_prefix("--link=") {
            Some(v) => v,
            None if arg == "--link" => iter.next().map_or("", String::as_str),
            None => {
                rest.push(arg.clone());
                continue;
            }
        };
        let is_path = value.contains(['/', '\\']) || [".a", ".o", ".so", ".dylib", ".lib"].iter().any(|ext| value.ends_with(ext));
        let is_name = !value.is_empty() && !value.starts_with('-') && value.chars().all(|c| c.is_ascii_alphanumeric() || "_-.+".contains(c));
        if is_path && Path::new(value).is_file() {
            links.push(value.to_owned());
        } else if !is_path && is_name {
            links.push(format!("-l{value}"));
        } else {
            eprintln!("error: `--link` needs a library name or an existing archive / object file, got `{value}`");
            return Err(ExitCode::FAILURE);
        }
    }
    Ok((rest, links))
}

/// The `sal_std_*` externs `module` declares, sorted and deduplicated.
fn stdlib_externs(module: &sal_core::Module) -> BTreeSet<&str> {
    module.items.iter().filter_map(|item| match item {
        sal_core::ast::Item::ExternFn(sig) if sal_mir::mir::extern_symbol(&sig.name).starts_with("sal_std_") => Some(sal_mir::mir::extern_symbol(&sig.name)),
        _ => None,
    }).collect()
}

// @sace-calls stage_prebuilt_archive
/// Copies the first prebuilt `libsal_stdlib_ffi.a` (next to `out`, the `sal` executable, or in a
/// cargo target directory) beside the object `out`; `None` when there is none.
fn stage_stdlib_archive(out: &Path) -> Option<PathBuf> {
    crate::flags::stage_prebuilt_archive(out, "libsal_stdlib_ffi.a", true)
}

// @sace-calls stdlib_externs
// @sace-calls stage_stdlib_archive
// @sace-calls stdlib_jit_symbols
/// After a native object build: stage `libsal_stdlib_ffi.a` beside `out` when the module declares
/// `sal_std_*` externs (a missing archive is a warning: the object itself is complete), and print
/// the extra link inputs in link order (object, `--link` inputs, stdlib FFI archive, then the
/// runtime archive printed above).
pub(crate) fn report_link_inputs(module: &sal_core::Module, out: &str, links: &[String]) {
    let externs = stdlib_externs(module);
    let known: BTreeSet<&str> = sal_stdlib_ffi::stdlib_jit_symbols().iter().map(|(name, _)| *name).collect();
    for name in externs.iter().filter(|name| !known.contains(*name)) {
        eprintln!("warning: extern `{name}` is not exported by this build's sal-stdlib-ffi");
    }
    let mut inputs = links.to_vec();
    if !externs.is_empty() {
        let names = externs.iter().copied().collect::<Vec<_>>().join(", ");
        if let Some(archive) = stage_stdlib_archive(Path::new(out)) {
            crate::output::line!("  stdlib FFI archive: `{}` (for {names}; link it before the runtime archive)", archive.display());
            inputs.push(archive.display().to_string());
        } else {
            eprintln!("warning: `{out}` needs `libsal_stdlib_ffi.a` for {names}, but none was found\n  hint: run `cargo build -p sal-stdlib-ffi`, then put the archive next to `sal` (or its `../lib`) or set CARGO_TARGET_DIR");
        }
    }
    if !inputs.is_empty() {
        crate::output::line!("  extra link inputs: {}", inputs.join(" "));
    }
}
