//! The fail-closed Lean kernel check behind `sal prove --lean` and `sal emit lean --prove`.
//!
//! `#print axioms` is no proof check: it reports on whatever constant carries the name (a user
//! `def` that took a theorem's name first) and calls a theorem whose proof hit the heartbeat
//! limit axiom-free although the kernel never accepted it. So a theorem counts only when BOTH
//!
//! 1. `lean --json` reports no `error` inside the theorem's source lines and none outside every
//!    theorem (the prelude, the module's definitions, the goal functions), and
//! 2. the check appended after the module finds it in the *kernel* environment
//!    (`(← getEnv).toKernelEnv`, not the elaborator's view, which keeps timed-out theorems) as a
//!    `theorem`, and `collectAxioms` names only axioms the caller allows.
//!
//! The appended check prints one line per theorem, prefixed by a fresh per-run marker, from a
//! source position after the module: nothing the module elaborates can speak for it. Lean runs
//! in a fresh `0o700` scratch directory that `mkdir` creates (never an existing path or a
//! symlink), so no other local user can plant or read the files.

use crate::lean_cmd::{lean_axiom_marker, lean_command};
use sal_codegen::emit::LeanEmitted;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::hash::{BuildHasher, Hasher, RandomState};
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

/// What the kernel check needs (`import Lean` would cost ~0.5 s more per run).
const LEAN_CHECK_IMPORTS: &str = "import Lean.Util.CollectAxioms\nimport Lean.Elab.Command\n";

/// Lines [`LEAN_CHECK_IMPORTS`] puts before the emitted source.
const LEAN_CHECK_IMPORT_LINES: usize = 2;

/// Scratch directories created by this process (part of every name).
static LEAN_SCRATCH_SEQ: AtomicU64 = AtomicU64::new(0);

/// A private scratch directory, removed on drop.
#[derive(Debug)]
pub(crate) struct LeanScratch(PathBuf);

impl LeanScratch {
    /// A fresh directory under the system temp dir: `sal-<tag>-<pid>-<seq>-<random>`.
    // @sace-calls create_in
    pub(crate) fn new(tag: &str) -> Result<Self, String> {
        Self::create_in(&std::env::temp_dir(), &|seq| {
            let mut h = RandomState::new().build_hasher();
            h.write_u64(seq);
            format!("sal-{tag}-{}-{seq}-{:016x}{:016x}", std::process::id(), h.finish(), RandomState::new().hash_one(seq))
        })
    }

    /// Creates `base/<name(seq)>` with `mkdir` (mode `0o700` on Unix), which fails on any
    /// existing entry, symlinks included; such a name is skipped for the next one.
    pub(crate) fn create_in(base: &Path, name: &dyn Fn(u64) -> String) -> Result<Self, String> {
        for _ in 0..32 {
            let dir = base.join(name(LEAN_SCRATCH_SEQ.fetch_add(1, Ordering::Relaxed)));
            let mut builder = std::fs::DirBuilder::new();
            #[cfg(unix)]
            std::os::unix::fs::DirBuilderExt::mode(&mut builder, 0o700);
            match builder.create(&dir) {
                Ok(()) => {
                    let meta = std::fs::symlink_metadata(&dir).map_err(|e| format!("cannot inspect {}: {e}", dir.display()))?;
                    if !meta.is_dir() || meta.file_type().is_symlink() {
                        return Err(format!("scratch directory {} is not a plain directory", dir.display()));
                    }
                    return Ok(Self(dir));
                }
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {}
                Err(e) => return Err(format!("cannot create a scratch directory in {}: {e}", base.display())),
            }
        }
        Err(format!("cannot create a fresh scratch directory in {}", base.display()))
    }

    /// The directory.
    #[cfg(test)]
    pub(crate) fn path(&self) -> &Path {
        &self.0
    }

    /// Writes the new file `name` (never an existing one) with `text`.
    pub(crate) fn write(&self, name: &str, text: &str) -> Result<PathBuf, String> {
        let file = self.0.join(name);
        std::fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&file)
            .and_then(|mut f| f.write_all(text.as_bytes()))
            .map_err(|e| format!("cannot write {}: {e}", file.display()))?;
        Ok(file)
    }
}

impl Drop for LeanScratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// The outcome of one checked `lean` run.
#[derive(Debug, Default)]
pub(crate) struct LeanRun {
    /// Theorems (relative to the namespace) the check accepted, with their axioms.
    pub accepted: BTreeMap<String, BTreeSet<String>>,
    /// Why each other theorem was rejected.
    pub rejected: BTreeMap<String, String>,
    /// `lean` exited successfully without a single error.
    pub clean: bool,
    /// The first error messages, for diagnostics.
    pub errors: Vec<String>,
    pub ms: u128,
}

/// `emitted` with the check imports before it and the kernel check after it, and the first
/// line of the check (fails when a recorded theorem span does not start its theorem).
pub(crate) fn lean_checked_source(emitted: &LeanEmitted, marker: &str) -> Result<(String, usize), String> {
    let lines: Vec<&str> = emitted.source.lines().collect();
    if emitted.theorem_lines.len() != emitted.theorems.len() {
        return Err("internal error: theorem spans do not match the theorems".to_string());
    }
    for (t, &(first, last)) in emitted.theorems.iter().zip(&emitted.theorem_lines) {
        let starts = first >= 1 && lines.get(first - 1).is_some_and(|l| l.starts_with(&format!("theorem {t} ")));
        if !starts || last < first || last > lines.len() {
            return Err(format!("internal error: the recorded span of theorem `{t}` does not hold it"));
        }
    }
    let mut out = format!("{LEAN_CHECK_IMPORTS}{}", emitted.source);
    if !out.ends_with('\n') {
        out.push('\n');
    }
    let check_line = out.lines().count() + 1;
    if emitted.theorems.is_empty() {
        return Ok((out, check_line));
    }
    let list: Vec<String> = emitted.theorems.iter().enumerate().map(|(i, t)| format!("({i}, `{}.{t})", emitted.namespace)).collect();
    let _ = writeln!(out, "open Lean Elab Command in\n#eval show CommandElabM Unit from do\n  let kenv := (← getEnv).toKernelEnv");
    let _ = writeln!(out, "  for (i, n) in [{}] do\n    match kenv.find? n with", list.join(", "));
    let _ = writeln!(out, "    | some (.thmInfo _) =>\n      let axs ← liftCoreM (collectAxioms n)\n      logInfo m!\"{marker} THM_OK {{i}} {{axs.toList}}\"");
    let _ = writeln!(out, "    | some _ => logInfo m!\"{marker} THM_FAIL {{i}} not_a_theorem\"\n    | none => logInfo m!\"{marker} THM_FAIL {{i}} not_in_kernel\"");
    Ok((out, check_line))
}

/// One `lean --json` message: severity, first and last line, text.
fn lean_message(line: &str) -> Option<(String, usize, usize, String)> {
    let v: Value = serde_json::from_str(line).ok()?;
    let at = |k: &str| v.get(k).and_then(|p| p.get("line")).and_then(Value::as_u64).and_then(|l| usize::try_from(l).ok());
    let first = at("pos")?;
    let last = if v.get("endPos").is_some_and(|e| !e.is_null()) { at("endPos")? } else { first };
    Some((v.get("severity")?.as_str()?.to_string(), first, last.max(first), v.get("data")?.as_str()?.to_string()))
}

/// The verdict of check line `data` (`None`: not a check line).
fn lean_verdict(data: &str, marker: &str) -> Option<(usize, Result<BTreeSet<String>, String>)> {
    let rest = data.strip_prefix(marker)?.strip_prefix(' ')?;
    let (kind, rest) = rest.split_once(' ')?;
    let (index, payload) = rest.split_once(' ')?;
    let index = index.parse().ok()?;
    match kind {
        "THM_OK" => {
            let list = payload.strip_prefix('[')?.strip_suffix(']')?;
            Some((index, Ok(list.split(',').map(str::trim).filter(|a| !a.is_empty()).map(str::to_string).collect())))
        }
        "THM_FAIL" => Some((index, Err(payload.to_string()))),
        _ => None,
    }
}

// @sace-calls lean_message
// @sace-calls lean_verdict
/// Judges `lean --json` output `stdout` of a [`lean_checked_source`] file (see the module docs);
/// `allowed` are the admissible axioms.
pub(crate) fn lean_judge(emitted: &LeanEmitted, stdout: &str, marker: &str, check_line: usize, allowed: &[&str]) -> LeanRun {
    let mut run = LeanRun::default();
    let spans: Vec<(usize, usize)> = emitted.theorem_lines.iter().map(|(a, b)| (a + LEAN_CHECK_IMPORT_LINES, b + LEAN_CHECK_IMPORT_LINES)).collect();
    let mut span_errors: BTreeMap<usize, String> = BTreeMap::new();
    let mut verdicts: BTreeMap<usize, Result<BTreeSet<String>, String>> = BTreeMap::new();
    let mut fatal: Option<String> = None;
    for line in stdout.lines().filter(|l| !l.trim().is_empty()) {
        let Some((severity, first, last, data)) = lean_message(line) else {
            fatal = Some(format!("unreadable lean output `{line}`"));
            continue;
        };
        if severity == "error" {
            let head = format!("line {first}: {}", data.lines().next().unwrap_or_default());
            let hit: Vec<usize> = (0..spans.len()).filter(|&i| spans[i].0 <= last && first <= spans[i].1).collect();
            if hit.is_empty() {
                fatal.get_or_insert_with(|| format!("error outside every theorem ({head})"));
            }
            hit.into_iter().for_each(|i| {
                span_errors.entry(i).or_insert_with(|| head.clone());
            });
            run.errors.push(head);
        } else if first >= check_line
            && let Some((i, v)) = lean_verdict(&data, marker)
            && (i >= emitted.theorems.len() || verdicts.insert(i, v).is_some())
        {
            fatal = Some(format!("unexpected kernel check line `{data}`"));
        }
    }
    for (i, t) in emitted.theorems.iter().enumerate() {
        let verdict = match (&fatal, span_errors.get(&i), verdicts.get(&i)) {
            (Some(f), _, _) => Err(f.clone()),
            (None, Some(e), _) => Err(e.clone()),
            (None, None, None) => Err("no kernel check verdict".to_string()),
            (None, None, Some(Err(why))) => Err(why.clone()),
            (None, None, Some(Ok(axs))) => match axs.iter().find(|a| !allowed.contains(&a.as_str())) {
                Some(bad) => Err(format!("depends on axiom `{bad}`")),
                None => Ok(axs.clone()),
            },
        };
        match verdict {
            Ok(axs) => {
                run.accepted.insert(t.clone(), axs);
            }
            Err(why) => {
                run.rejected.insert(t.clone(), why);
            }
        }
    }
    run.clean = fatal.is_none() && run.errors.is_empty();
    run
}

/// Spool both streams to private files so a full pipe cannot block the
/// child while we poll. Discard all output on timeout, including verdicts.
// @sace-calls lean_command
fn bounded_lean(file: &Path, scratch: &LeanScratch, timeout: Duration) -> Result<std::process::Output, String> {
    let stream = |name: &str| std::fs::File::create_new(scratch.0.join(name))
        .map_err(|e| format!("cannot create Lean {name}: {e}"));
    let start = Instant::now();
    let mut child = lean_command().args(["--json", "-DmaxHeartbeats=400000"]).arg(file)
        .stdin(std::process::Stdio::null()).stdout(stream("stdout")?).stderr(stream("stderr")?)
        .spawn().map_err(|e| format!("cannot run `lean` ({e}): install Lean 4.36 with elan, or set SAL_LEAN"))?;
    let status = loop {
        match child.try_wait() {
            Ok(Some(status)) => break status,
            Ok(None) if start.elapsed() < timeout => {
                std::thread::sleep(timeout.saturating_sub(start.elapsed()).min(Duration::from_millis(10)));
            }
            result => {
                let _ = child.kill();
                child.wait().map_err(|e| format!("cannot reap Lean: {e}"))?;
                result.map_err(|e| format!("cannot wait for Lean: {e}"))?;
                return Err(format!("Lean timed out after {} ms", timeout.as_millis()));
            }
        }
    };
    let read = |name: &str| std::fs::read(scratch.0.join(name)).map_err(|e| format!("cannot read Lean {name}: {e}"));
    Ok(std::process::Output { status, stdout: read("stdout")?, stderr: read("stderr")? })
}

/// Default wall-clock backstop for one Lean run. Heartbeats bound every theorem; this only
/// stops a stuck process, and kernel-evaluated finite-domain laws (`decide +kernel` over a
/// `UInt8`, e.g. `sace-v3` `bloomSingleBit`) legitimately take tens of seconds.
const LEAN_DEFAULT_TIMEOUT: Duration = Duration::from_secs(120);

// @sace-calls bounded_lean
// @sace-calls lean_checked_source
// @sace-calls lean_judge
// @sace-calls lean_axiom_marker
// @sace-calls new
// @sace-calls write
/// Kernel-checks `emitted` in a fresh scratch directory (`tag` names it); `allowed` are the
/// admissible axioms. Fails if Lean cannot run or exceeds its deadline.
pub(crate) fn lean_check_run(emitted: &LeanEmitted, tag: &str, allowed: &[&str], timeout: Option<Duration>) -> Result<LeanRun, String> {
    let marker = lean_axiom_marker();
    let (source, check_line) = lean_checked_source(emitted, &marker)?;
    let scratch = LeanScratch::new(tag)?;
    let file = scratch.write("SalCheck.lean", &source)?;
    let started = Instant::now();
    let out = bounded_lean(&file, &scratch, timeout.unwrap_or(LEAN_DEFAULT_TIMEOUT))?;
    let mut run = lean_judge(emitted, &String::from_utf8_lossy(&out.stdout), &marker, check_line, allowed);
    run.ms = started.elapsed().as_millis();
    let stderr = String::from_utf8_lossy(&out.stderr);
    // A signal, a failure without an error message, or a Lean `PANIC` (which Lean survives with
    // a default value) leaves nothing to trust.
    let broken = out.status.code().is_none() || (!out.status.success() && run.errors.is_empty()) || stderr.contains("PANIC");
    if broken {
        let why = format!("lean failed ({}): {}", out.status, stderr.lines().next().unwrap_or_default());
        run.errors.push(why.clone());
        for (t, _) in std::mem::take(&mut run.accepted) {
            run.rejected.insert(t, why.clone());
        }
    }
    run.clean = run.clean && out.status.success() && !broken;
    Ok(run)
}

#[cfg(test)]
#[path = "tests/lean_check_tests.rs"]
mod tests;
