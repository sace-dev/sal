//! The project's own compiler as the final word on code the embedded checker refuses.
//!
//! `sal-core` is the Stage 0 checker. It refuses some programs the SAL specification allows: it
//! treats a value copied out of a list as an alias of that list, so reassigning a list after its
//! loop ended, or passing a loop item to an allocating function, is an error. A repository whose
//! `sace.toml` sets `[adapters.sal] checker = "project"` has such a refusal checked again by the
//! `sal` compiler that the server's operator names in `SAL_SACE_CHECKER`.

use crate::SPUR_LANGUAGE;
use crate::project::{lines_above_entry, render_container_projection};
use sace_model::{Diagnostic, Snapshot, SymbolId, SymbolMapEntry};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::io::Read as _;
use std::path::{Component, Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

const COMPILER_ENV: &str = "SAL_SACE_CHECKER";
const SPUR_COMPILER_ENV: &str = "SPUR_SACE_CHECKER";
const TIME_LIMIT: Duration = Duration::from_secs(45);

/// The most a compiler may print; one that prints more is stopped and gives no verdict.
const REPORT_LIMIT: u64 = 1 << 20;

type SymbolMaps = BTreeMap<String, Vec<SymbolMapEntry>>;

/// The compiler named by `SAL_SACE_CHECKER`, read once per process.
pub(super) fn configured() -> Option<&'static Path> {
    static COMPILER: OnceLock<Option<PathBuf>> = OnceLock::new();
    COMPILER
        .get_or_init(|| {
            std::env::var_os(COMPILER_ENV)
                .filter(|path| !path.is_empty())
                .map(PathBuf::from)
        })
        .as_deref()
}

/// The compiler named by `SPUR_SACE_CHECKER` (or `SAL_SACE_CHECKER` as fallback), read once.
pub(super) fn configured_for(language: &str) -> Option<&'static Path> {
    if language == SPUR_LANGUAGE {
        static SPUR_COMPILER: OnceLock<Option<PathBuf>> = OnceLock::new();
        SPUR_COMPILER
            .get_or_init(|| {
                std::env::var_os(SPUR_COMPILER_ENV)
                    .or_else(|| std::env::var_os(COMPILER_ENV))
                    .filter(|path| !path.is_empty())
                    .map(PathBuf::from)
                    .or_else(|| {
                        let home = std::env::var_os("HOME")?;
                        let candidate = PathBuf::from(home).join(".local/bin/spur3");
                        candidate.is_file().then_some(candidate)
                    })
            })
            .as_deref()
    } else {
        configured()
    }
}

/// A directory only this user can enter, removed on drop.
struct ScratchDir(PathBuf);

impl ScratchDir {
    fn create() -> Option<Self> {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let serial = NEXT.fetch_add(1, Ordering::Relaxed);
        let name = format!("sal-sace-check-{}-{serial}", std::process::id());
        let dir = std::env::temp_dir().join(name);
        let mut builder = std::fs::DirBuilder::new();
        #[cfg(unix)]
        std::os::unix::fs::DirBuilderExt::mode(&mut builder, 0o700);
        builder.create(&dir).ok()?;
        Some(Self(dir))
    }
}

impl Drop for ScratchDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// A running compiler in a process group of its own. Dropping it stops the whole group.
struct Running(Child);

impl Drop for Running {
    fn drop(&mut self) {
        // Also after a normal exit, for what the compiler left running.
        #[cfg(unix)]
        let _ = Command::new("/bin/kill")
            .args(["-s", "KILL", "--", &format!("-{}", self.0.id())])
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status();
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

/// What `compiler` says about `to_check` in the SAL files of `snapshot`. `None` when it gives no
/// usable verdict (see [`verdict`]), so the caller keeps the embedded checker's refusal.
// @sace-calls run
// @sace-calls verdict
pub(super) fn recheck_for(
    snapshot: &Snapshot,
    to_check: &BTreeSet<SymbolId>,
    compiler: &Path,
    language: &str,
) -> Option<Result<(), Vec<Diagnostic>>> {
    let dir = ScratchDir::create()?;
    let sources = dir.0.join("src");
    let mut maps = SymbolMaps::new();
    for (id, container) in &snapshot.containers {
        if container.language != language {
            continue;
        }
        let projected = render_container_projection(snapshot, id).ok()?;
        for (path, text) in projected.files {
            let relative = Path::new(&path);
            if !relative
                .components()
                .all(|part| matches!(part, Component::Normal(_)))
            {
                return None;
            }
            let file = sources.join(relative);
            std::fs::create_dir_all(file.parent()?).ok()?;
            std::fs::write(file, text).ok()?;
        }
        maps.extend(projected.maps);
    }
    let (status, report) = run(compiler, &dir.0, &sources, maps.keys())?;
    verdict(status, &report, &maps, snapshot, to_check)
}

/// Run `compiler check --json <files>` in `sources`: its exit status, and what it printed. `None`
/// when it cannot run, does not exit by itself, or prints more than [`REPORT_LIMIT`].
fn run<'a>(
    compiler: &Path,
    scratch: &Path,
    sources: &Path,
    files: impl Iterator<Item = &'a String>,
) -> Option<(i32, String)> {
    let report = scratch.join("report");
    // `sal3` reports on standard error.
    let output = std::fs::File::create(&report).ok()?;
    // The system enforces the file size limit, also for what the compiler starts: polling alone
    // would let a fast or an escaped writer fill the disk. Shells count `ulimit -f` in units of
    // 512 or 1024 bytes.
    let mut command = Command::new("/bin/sh");
    command
        .args(["-c", "ulimit -f 4096 && exec \"$0\" \"$@\""])
        .arg(compiler)
        .args(["check", "--json"])
        .args(files.map(|file| format!("./{file}")))
        .current_dir(sources)
        .env_clear()
        .env("PATH", "/usr/bin:/bin")
        .env("HOME", scratch)
        .env("TMPDIR", scratch)
        .stdin(Stdio::null())
        .stdout(output.try_clone().ok()?)
        .stderr(output);
    #[cfg(unix)]
    std::os::unix::process::CommandExt::process_group(&mut command, 0);
    let mut running = Running(command.spawn().ok()?);
    let started = Instant::now();
    let status = loop {
        if std::fs::metadata(&report).ok()?.len() > REPORT_LIMIT
            || started.elapsed() >= TIME_LIMIT
        {
            return None;
        }
        match running.0.try_wait().ok()? {
            Some(status) => break status,
            None => std::thread::sleep(Duration::from_millis(5)),
        }
    };
    let mut text = String::new();
    let read = std::fs::File::open(&report)
        .ok()?
        .take(REPORT_LIMIT + 1)
        .read_to_string(&mut text)
        .ok()?;
    (u64::try_from(read).ok()? <= REPORT_LIMIT).then_some((status.code()?, text))
}

/// Judge `to_check` by a report of one JSON value per line. `None`, so no verdict, unless
///
/// - the compiler exited with 0 and reported no error, or with 1 and reported at least one,
/// - it printed nothing but its report, and
/// - every error is one in a function whose symbol its location gives (after any other error the
///   compiler checks no function bodies).
// @sace-calls locate
// @sace-calls lines_above_entry
fn verdict(
    status: i32,
    report: &str,
    maps: &SymbolMaps,
    snapshot: &Snapshot,
    to_check: &BTreeSet<SymbolId>,
) -> Option<Result<(), Vec<Diagnostic>>> {
    let checked = |name: &str| {
        to_check.iter().any(|id| {
            let symbol = snapshot.symbols.get(id);
            symbol.is_some_and(|symbol| symbol.display_name == name)
        })
    };
    let mut refusals = Vec::new();
    let (mut lines, mut errors) = (0_usize, 0_usize);
    for line in report.lines().filter(|line| !line.trim().is_empty()) {
        lines += 1;
        let item: Value = serde_json::from_str(line).ok()?;
        if item.as_array().is_some_and(Vec::is_empty) {
            continue;
        }
        match item["severity"].as_str()? {
            "error" => errors += 1,
            _ => continue,
        }
        if !FUNCTION_ERRORS.contains(&item["code"].as_u64()?) {
            return None;
        }
        let (id, first_line) = locate(&item, maps)?;
        if to_check.contains(id) {
            let line = u32::try_from(item["line"].as_u64()?).ok()?;
            let above = snapshot.symbols.get(id).map_or(0, |symbol| lines_above_entry(&symbol.body));
            refusals.push(Diagnostic {
                symbol_id: id.clone(),
                line: line.saturating_sub(first_line) + u32::try_from(above).ok()?,
                message: item["message"].as_str()?.to_owned(),
                suggestion: item["suggestion"]
                    .as_str()
                    .or_else(|| item["hint"].as_str())
                    .map(str::to_owned),
            });
        } else if item["symbol"].as_str().is_some_and(checked) {
            return None;
        }
        // Else a symbol outside `to_check`: its own dependencies may be missing from the snapshot.
    }
    match (status, errors) {
        (0, 0) if lines > 0 => Some(Ok(())),
        (1, 1..) if refusals.is_empty() => Some(Ok(())),
        (1, 1..) => Some(Err(refusals)),
        _ => None,
    }
}

/// The symbol a diagnostic starts in, and how many lines precede it in its file.
fn locate<'a>(item: &Value, maps: &'a SymbolMaps) -> Option<(&'a SymbolId, u32)> {
    let file = item["file"].as_str()?;
    let offset = usize::try_from(item["startOffset"].as_u64()?).ok()?;
    maps.get(file.strip_prefix("./").unwrap_or(file))?
        .iter()
        .find(|entry| (entry.start_byte..entry.end_byte).contains(&offset))
        .and_then(|entry| Some((entry.symbol_id.as_ref()?, entry.line_offset)))
}

/// Codes of errors in one function.
const FUNCTION_ERRORS: std::ops::Range<u64> = 3000..4000;
