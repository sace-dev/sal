//! Solver discovery and the parallel worker pool.
//!
//! `--solver auto|rust|bitwuzla|z3|cross`: `rust` runs no external solver (Tier 0 and the
//! pre-filter only); `bitwuzla` / `z3` require that binary; `cross` requires both, and an
//! obligation is `smt2` only when both answer `unsat`; `auto` uses whatever is installed. A
//! missing binary is a note and a graceful fallback, never an error. Binaries come from
//! `$SAL_BITWUZLA` / `$SAL_Z3`, else `PATH`.

use super::vc::SmtQuery;
use super::worker::{ProcessTransport, SolverAnswer, SolverWorker, Spawner, Transport};
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Duration;

/// An external SMT solver.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SolverKind {
    Bitwuzla,
    Z3,
}

impl SolverKind {
    #[must_use]
    pub const fn binary(self) -> &'static str {
        match self {
            Self::Bitwuzla => "bitwuzla",
            Self::Z3 => "z3",
        }
    }

    const fn env_var(self) -> &'static str {
        match self {
            Self::Bitwuzla => "SAL_BITWUZLA",
            Self::Z3 => "SAL_Z3",
        }
    }

    /// Command-line arguments for interactive SMT-LIB2 on stdin.
    fn args(self) -> Vec<String> {
        match self {
            Self::Bitwuzla => vec!["--lang".into(), "smt2".into()],
            Self::Z3 => vec!["-in".into(), "-smt2".into()],
        }
    }

    /// Commands sent once after spawning.
    #[must_use]
    pub fn preamble(self) -> String {
        let logic = if self == Self::Bitwuzla { "(set-logic QF_ABV)\n" } else { "" };
        format!("(set-option :print-success false)\n(set-option :produce-models true)\n{logic}")
    }
}

/// An installed solver.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SolverInfo {
    pub kind: SolverKind,
    pub path: PathBuf,
    pub version: String,
}

/// `--solver` choice.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SolverChoice {
    Auto,
    Rust,
    Bitwuzla,
    Z3,
    Cross,
}

impl SolverChoice {
    #[must_use]
    pub fn parse(text: &str) -> Option<Self> {
        Some(match text {
            "auto" => Self::Auto,
            "rust" => Self::Rust,
            "bitwuzla" => Self::Bitwuzla,
            "z3" => Self::Z3,
            "cross" => Self::Cross,
            _ => return None,
        })
    }
}

fn pool_executable(p: &Path) -> bool {
    p.is_file()
}

// @sace-calls binary
// @sace-calls env_var
// @sace-calls pool_executable
/// Locates `kind` (`$SAL_*` override, else `PATH`) and reads its version.
#[must_use]
pub fn detect_solver(kind: SolverKind) -> Option<SolverInfo> {
    let path = match std::env::var_os(kind.env_var()) {
        Some(p) => Some(PathBuf::from(p)).filter(|p| pool_executable(p)),
        None => std::env::var_os("PATH").and_then(|paths| std::env::split_paths(&paths).map(|d| d.join(kind.binary())).find(|p| pool_executable(p))),
    }?;
    let out = std::process::Command::new(&path).arg("--version").output().ok()?;
    let text = String::from_utf8_lossy(&out.stdout);
    let version = text.lines().next().unwrap_or("").trim().to_string();
    Some(SolverInfo { kind, path, version })
}

/// The engines a run uses, plus notes on what was unavailable.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SolverPlan {
    pub engines: Vec<SolverInfo>,
    pub notes: Vec<String>,
}

impl SolverPlan {
    // @sace-calls binary
    /// The solver part of a proof-cache key: engine names and versions (never timeouts,
    /// thread counts or seeds).
    #[must_use]
    pub fn solver_id(&self) -> String {
        let mut parts = vec!["tier0".to_string()];
        parts.extend(self.engines.iter().map(|e| format!("{}[{}]", e.kind.binary(), e.version)));
        parts.join("+")
    }
}

// @sace-calls binary
// @sace-calls env_var
// @sace-calls detect_solver
/// Resolves `choice` against what is installed (`detect` is injectable for tests).
pub fn plan_solvers(choice: SolverChoice, detect: &dyn Fn(SolverKind) -> Option<SolverInfo>) -> SolverPlan {
    let want: &[SolverKind] = match choice {
        SolverChoice::Rust => &[],
        SolverChoice::Bitwuzla => &[SolverKind::Bitwuzla],
        SolverChoice::Z3 => &[SolverKind::Z3],
        SolverChoice::Cross | SolverChoice::Auto => &[SolverKind::Bitwuzla, SolverKind::Z3],
    };
    let mut plan = SolverPlan::default();
    for k in want {
        match detect(*k) {
            Some(info) => plan.engines.push(info),
            None if choice != SolverChoice::Auto => plan.notes.push(format!("`{}` not found (set ${} or add it to PATH): falling back", k.binary(), k.env_var())),
            None => {}
        }
    }
    if choice == SolverChoice::Cross && plan.engines.len() < 2 {
        plan.notes.push("`--solver cross` needs both bitwuzla and z3: obligations proved by one solver are smt1".into());
    }
    if plan.engines.is_empty() && choice != SolverChoice::Rust {
        plan.notes.push("no SMT solver available: Tier 0 and the property pre-filter only".into());
    }
    plan
}

// @sace-calls args
/// The spawner of a real solver process.
#[must_use]
pub fn process_spawner(info: &SolverInfo) -> Spawner {
    let (path, args) = (info.path.clone(), info.kind.args());
    std::sync::Arc::new(move || ProcessTransport::spawn(&path, &args).map(|t| Box::new(t) as Box<dyn Transport>))
}

/// One query for each engine: `queries[i][e]` goes to engine `e` (`None`: the engine cannot
/// answer it, e.g. Bitwuzla on an exact-integer `Decimal` query).
pub type QueryRow = Vec<Option<SmtQuery>>;

/// Answers `rows` with `jobs` threads, each owning one worker per engine (`spawners[e]`);
/// an engine without a query in a row answers `None`.
#[must_use]
pub fn run_pool(spawners: &[(Spawner, String)], rows: &[QueryRow], jobs: usize, timeout: Duration) -> Vec<Vec<Option<SolverAnswer>>> {
    let next = AtomicUsize::new(0);
    let results: Mutex<Vec<Option<Vec<Option<SolverAnswer>>>>> = Mutex::new(vec![None; rows.len()]);
    let jobs = jobs.clamp(1, rows.len().max(1));
    std::thread::scope(|s| {
        for _ in 0..jobs {
            s.spawn(|| {
                let mut workers: Vec<SolverWorker> = spawners
                    .iter()
                    .map(|(sp, pre)| SolverWorker::new(std::sync::Arc::clone(sp), pre.clone(), timeout))
                    .collect();
                loop {
                    let i = next.fetch_add(1, Ordering::SeqCst);
                    let Some(row) = rows.get(i) else { break };
                    let answers: Vec<Option<SolverAnswer>> = workers.iter_mut().zip(row).map(|(w, q)| q.as_ref().map(|q| w.check(q))).collect();
                    if let Ok(mut r) = results.lock() {
                        r[i] = Some(answers);
                    }
                }
            });
        }
    });
    results.into_inner().unwrap_or_default().into_iter().map(Option::unwrap_or_default).collect()
}
