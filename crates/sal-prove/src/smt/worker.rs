//! A persistent SMT solver worker over stdin / stdout (no FFI, `unsafe_code = "forbid"`).
//!
//! Protocol, per obligation `n`: `(push 1)`, the query, `(check-sat)`, `(echo "sal-ob-<n>")`;
//! on `sat`, `(get-value ..)` and `(echo "sal-mv-<n>")`; then `(pop 1)`. A verdict is accepted
//! only when the solver printed exactly one line, `unsat` / `sat` / `unknown`, immediately
//! followed by the exact marker of *this* obligation. Anything else (an error line, a stale or
//! foreign marker, extra output, a timeout, a crash) kills the worker, which respawns on the
//! next query, and the obligation is unknown: a desynchronized solver can never prove
//! anything.

use super::model::model_request;
use super::vc::SmtQuery;
use std::io::{BufRead, BufReader, Write};
use std::path::PathBuf;
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::mpsc::{Receiver, RecvTimeoutError, channel};
use std::time::{Duration, Instant};

/// A line-oriented connection to a solver.
pub trait Transport: Send {
    /// Sends SMT-LIB text.
    ///
    /// # Errors
    /// The solver is gone.
    fn send(&mut self, text: &str) -> Result<(), String>;
    /// The next output line, or `Ok(None)` when `deadline` passes first.
    ///
    /// # Errors
    /// The solver exited.
    fn read_line(&mut self, deadline: Instant) -> Result<Option<String>, String>;
}

/// Creates a fresh transport (a solver process, or a scripted one in tests).
pub type Spawner = std::sync::Arc<dyn Fn() -> Result<Box<dyn Transport>, String> + Send + Sync>;

/// A solver child process; killed when dropped.
pub struct ProcessTransport {
    child: Child,
    stdin: ChildStdin,
    lines: Receiver<String>,
}

impl ProcessTransport {
    // @sace-calls args
    /// Spawns `program args..` with piped stdin / stdout (stderr discarded).
    ///
    /// # Errors
    /// The program cannot be started.
    pub fn spawn(program: &PathBuf, args: &[String]) -> Result<Self, String> {
        let mut child = Command::new(program)
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .map_err(|e| format!("cannot start {}: {e}", program.display()))?;
        let stdin = child.stdin.take().ok_or("no solver stdin")?;
        let stdout = child.stdout.take().ok_or("no solver stdout")?;
        let (tx, lines) = channel();
        std::thread::spawn(move || {
            for line in BufReader::new(stdout).lines().map_while(Result::ok) {
                if tx.send(line).is_err() {
                    break;
                }
            }
        });
        Ok(Self { child, stdin, lines })
    }
}

impl Transport for ProcessTransport {
    fn send(&mut self, text: &str) -> Result<(), String> {
        self.stdin.write_all(text.as_bytes()).and_then(|()| self.stdin.flush()).map_err(|e| format!("solver stdin: {e}"))
    }

    fn read_line(&mut self, deadline: Instant) -> Result<Option<String>, String> {
        let wait = deadline.saturating_duration_since(Instant::now());
        match self.lines.recv_timeout(wait) {
            Ok(l) => Ok(Some(l)),
            Err(RecvTimeoutError::Timeout) => Ok(None),
            Err(RecvTimeoutError::Disconnected) => Err("solver exited".into()),
        }
    }
}

impl Drop for ProcessTransport {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// A solver's answer to one query.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SolverAnswer {
    Unsat,
    /// `sat` with the raw `get-value` response (when it was read cleanly).
    Sat(Option<String>),
    Unknown(String),
}

/// One persistent solver process with strict framing.
pub struct SolverWorker {
    spawn: Spawner,
    preamble: String,
    t: Option<Box<dyn Transport>>,
    next_id: u64,
    pub timeout: Duration,
    /// Workers killed after a desync, timeout or crash.
    pub respawns: u32,
}

/// `true` when `line` is an echo of `marker` (bare or quoted).
fn worker_is_marker(line: &str, marker: &str) -> bool {
    let l = line.trim();
    l == marker || l.strip_prefix('"').and_then(|x| x.strip_suffix('"')) == Some(marker)
}

impl SolverWorker {
    #[must_use]
    pub fn new(spawn: Spawner, preamble: String, timeout: Duration) -> Self {
        Self { spawn, preamble, t: None, next_id: 0, timeout, respawns: 0 }
    }

    fn kill(&mut self) {
        if self.t.take().is_some() {
            self.respawns += 1;
        }
    }

    /// The live transport (spawned and initialized on demand).
    fn live(&mut self) -> Result<&mut Box<dyn Transport>, String> {
        if self.t.is_none() {
            let mut t = (self.spawn)()?;
            t.send(&self.preamble)?;
            self.t = Some(t);
        }
        self.t.as_mut().ok_or_else(|| "no solver".to_string())
    }

    // @sace-calls live
    // @sace-calls worker_is_marker
    /// Lines printed before `marker` (`Err` on timeout, crash, or a foreign marker).
    fn until_marker(&mut self, marker: &str, deadline: Instant) -> Result<Vec<String>, String> {
        let t = self.live()?;
        let mut out = Vec::new();
        loop {
            let Some(line) = t.read_line(deadline)? else { return Err("timeout".into()) };
            if worker_is_marker(&line, marker) {
                return Ok(out);
            }
            let l = line.trim();
            if l.starts_with("sal-ob-") || l.starts_with("\"sal-ob-") || l.starts_with("sal-mv-") || l.starts_with("\"sal-mv-") {
                return Err(format!("desync: stale marker `{l}` while waiting for `{marker}`"));
            }
            if !l.is_empty() {
                out.push(l.to_string());
            }
            if out.len() > 4096 {
                return Err("runaway solver output".into());
            }
        }
    }

    // @sace-calls live
    // @sace-calls until_marker
    // @sace-calls kill
    // @sace-calls model_request
    /// Checks one query; any protocol violation kills the worker and answers unknown.
    pub fn check(&mut self, q: &SmtQuery) -> SolverAnswer {
        let id = self.next_id;
        self.next_id += 1;
        let deadline = Instant::now().checked_add(self.timeout).unwrap_or_else(Instant::now);
        let marker = format!("sal-ob-{id}");
        let sent = self.live().and_then(|t| t.send(&format!("(push 1)\n{}(check-sat)\n(echo \"{marker}\")\n", q.script)));
        if let Err(e) = sent {
            self.kill();
            return SolverAnswer::Unknown(e);
        }
        let lines = match self.until_marker(&marker, deadline) {
            Ok(l) => l,
            Err(e) => {
                self.kill();
                return SolverAnswer::Unknown(e);
            }
        };
        let answer = match lines.iter().map(String::as_str).collect::<Vec<_>>().as_slice() {
            ["unsat"] => SolverAnswer::Unsat,
            ["unknown"] => SolverAnswer::Unknown("solver answered unknown".into()),
            ["sat"] => {
                if q.params.iter().all(|p| p.leaves.is_empty()) {
                    SolverAnswer::Sat(Some("()".to_string()))
                } else {
                    let mv = format!("sal-mv-{id}");
                    let asked = self.live().and_then(|t| t.send(&format!("{}\n(echo \"{mv}\")\n", model_request(&q.params))));
                    match asked.and_then(|()| self.until_marker(&mv, deadline)) {
                        Ok(model) => SolverAnswer::Sat(Some(model.join(" "))),
                        Err(e) => {
                            self.kill();
                            return SolverAnswer::Unknown(format!("model: {e}"));
                        }
                    }
                }
            }
            other => {
                let shown: Vec<&str> = other.iter().take(3).copied().collect();
                self.kill();
                return SolverAnswer::Unknown(format!("protocol mismatch: {shown:?}"));
            }
        };
        if let Err(e) = self.live().and_then(|t| t.send("(pop 1)\n")) {
            self.kill();
            return SolverAnswer::Unknown(e);
        }
        answer
    }
}

/// The canned-response function of a [`ScriptedTransport`].
pub type Responder = Box<dyn FnMut(&str) -> Vec<String> + Send>;

/// A transport replaying canned responses: `respond(sent text)` returns the lines the
/// "solver" prints for it (for protocol tests without a solver binary).
pub struct ScriptedTransport {
    respond: Responder,
    pending: std::collections::VecDeque<String>,
}

impl ScriptedTransport {
    #[must_use]
    pub fn new(respond: Responder) -> Self {
        Self { respond, pending: std::collections::VecDeque::new() }
    }
}

impl Transport for ScriptedTransport {
    fn send(&mut self, text: &str) -> Result<(), String> {
        let lines = (self.respond)(text);
        self.pending.extend(lines);
        Ok(())
    }

    fn read_line(&mut self, _deadline: Instant) -> Result<Option<String>, String> {
        Ok(self.pending.pop_front())
    }
}
