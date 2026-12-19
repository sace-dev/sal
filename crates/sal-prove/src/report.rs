//! `sal prove` reports: one verdict per obligation, rendered for humans or as NDJSON (one JSON
//! object per obligation, then one `summary` object).

use crate::obligation::{Obligation, ObligationVerdict, TrustLevel};
use std::collections::BTreeMap;
use std::fmt::Write as _;

/// The verdict on one obligation and where it came from.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ObligationResult {
    pub obligation: Obligation,
    pub verdict: ObligationVerdict,
    /// Reused from an authenticated proof-cache entry.
    pub cached: bool,
}

/// Everything one `sal prove` run decided.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ProveReport {
    pub results: Vec<ObligationResult>,
    /// Functions / laws `FIR` cannot represent yet, with the reason.
    pub skipped: Vec<(String, String)>,
    /// Laws the pre-filter refuted without pinning a single site.
    pub failures: Vec<String>,
    /// Internal soundness errors (a proved site that a concrete run trapped): elision is off.
    pub soundness_errors: Vec<String>,
    pub notes: Vec<String>,
    /// SAL location and `UNKNOWN` hint of obligations, by id (see [`crate::hints`]).
    pub site_notes: BTreeMap<String, SiteNote>,
    /// SAL-level diagnostics of failed Lean proofs (multi-line blocks).
    pub diagnostics: Vec<String>,
    pub micros: u128,
}

/// Verdict counts of a report.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ReportCounts {
    pub proved: BTreeMap<TrustLevel, usize>,
    pub refuted: usize,
    pub unknown: usize,
    pub cached: usize,
}

impl ReportCounts {
    #[must_use]
    pub fn proved_total(&self) -> usize {
        self.proved.values().sum()
    }
}

/// JSON string literal of `s`.
#[must_use]
pub fn json_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if u32::from(c) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", u32::from(c));
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

impl ProveReport {
    

    #[must_use]
    pub fn counts(&self) -> ReportCounts {
        let mut c = ReportCounts::default();
        for r in &self.results {
            match &r.verdict {
                ObligationVerdict::Proved(t) => *c.proved.entry(*t).or_default() += 1,
                ObligationVerdict::Refuted { .. } => c.refuted += 1,
                ObligationVerdict::Unknown(_) => c.unknown += 1,
            }
            c.cached += usize::from(r.cached);
        }
        c
    }

    /// `true` when nothing was refuted and no soundness error was raised.
    #[must_use]
    pub fn is_ok(&self) -> bool {
        self.failures.is_empty() && self.soundness_errors.is_empty() && !self.results.iter().any(|r| r.verdict.is_refuted())
    }

    /// The verdict of obligation `id` (`<owner>#s<site>`).
    #[must_use]
    pub fn verdict(&self, id: &str) -> Option<&ObligationVerdict> {
        self.results.iter().find(|r| r.obligation.id() == id).map(|r| &r.verdict)
    }

    fn summary_line(&self) -> String {
        let c = self.counts();
        let levels: Vec<String> = c.proved.iter().map(|(t, n)| format!("{n} {}", t.as_str())).collect();
        let ms = self.micros / 1000;
        let tenths = (self.micros % 1000) / 100;
        format!(
            "prove: {} obligations: {} proved ({}), {} refuted, {} unknown; {} cached, {} skipped in {ms}.{tenths} ms",
            self.results.len(),
            c.proved_total(),
            if levels.is_empty() { "none".to_string() } else { levels.join(", ") },
            c.refuted,
            c.unknown,
            c.cached,
            self.skipped.len()
        )
    }// @sace-calls summary_line
    // @sace-calls report_note_lines
    
/// Human-readable report: one line per obligation, then notes and a summary line.
    #[must_use]
    pub fn render_human(&self) -> String {
        let mut out = String::new();
        for r in &self.results {
            let (tag, detail) = match &r.verdict {
                ObligationVerdict::Proved(t) => (format!("PROVED  {:<6}", t.as_str()), String::new()),
                ObligationVerdict::Refuted { counterexample, replay_verified } => {
                    let replay = if *replay_verified { "replayed" } else { "not replayed" };
                    ("REFUTED       ".to_string(), format!("\n    counterexample ({replay}): {counterexample}"))
                }
                ObligationVerdict::Unknown(why) => ("UNKNOWN       ".to_string(), format!(" ({why})")),
            };
            let cached = if r.cached { " [cached]" } else { "" };
            let _ = writeln!(out, "{tag} {}  {}{cached}{detail}", r.obligation.id(), r.obligation.describe());
            if r.verdict.proved_at().is_none()
                && let Some(note) = self.site_notes.get(&r.obligation.id())
            {
                report_note_lines(note, &mut out);
            }
        }
        for (name, why) in &self.skipped {
            let _ = writeln!(out, "SKIPPED       {name}: {why}");
        }
        for f in &self.failures {
            let _ = writeln!(out, "FAILED        {f}");
        }
        for e in &self.soundness_errors {
            let _ = writeln!(out, "SOUNDNESS ERROR: {e} (check elision disabled)");
        }
        for d in &self.diagnostics {
            let _ = writeln!(out, "{d}");
        }
        for n in &self.notes {
            let _ = writeln!(out, "note: {n}");
        }
        out.push_str(&self.summary_line());
        out.push('\n');
        out
    }
    // @sace-calls json_str
    // @sace-calls report_note_json
    /// NDJSON report: one object per obligation, then a `summary` object.
    #[must_use]
    pub fn render_ndjson(&self) -> String {
        let mut out = String::new();
        for r in &self.results {
            let o = &r.obligation;
            let (status, extra) = match &r.verdict {
                ObligationVerdict::Proved(t) => ("proved", format!(",\"trust\":{}", json_str(t.as_str()))),
                ObligationVerdict::Refuted { counterexample, replay_verified } => {
                    ("refuted", format!(",\"counterexample\":{},\"replay_verified\":{replay_verified}", json_str(counterexample)))
                }
                ObligationVerdict::Unknown(why) => ("unknown", format!(",\"reason\":{}", json_str(why))),
            };
            let _ = writeln!(
                out,
                "{{\"obligation\":{},\"owner\":{},\"site\":{},\"kind\":{},\"status\":\"{status}\"{extra},\"cached\":{}{}}}",
                json_str(&o.id()),
                json_str(&o.owner),
                o.site.id.0,
                json_str(&format!("{:?}", o.site.kind)),
                r.cached,
                report_note_json(self.site_notes.get(&o.id()), r.verdict.proved_at().is_none())
            );
        }
        let c = self.counts();
        let proved: Vec<String> = c.proved.iter().map(|(t, n)| format!("{}:{n}", json_str(t.as_str()))).collect();
        let _ = writeln!(
            out,
            "{{\"summary\":true,\"obligations\":{},\"proved\":{{{}}},\"refuted\":{},\"unknown\":{},\"cached\":{},\"skipped\":{},\"failures\":{},\"soundness_errors\":{},\"micros\":{},\"ok\":{},\"notes\":[{}]{}}}",
            self.results.len(),
            proved.join(","),
            c.refuted,
            c.unknown,
            c.cached,
            self.skipped.len(),
            self.failures.len(),
            self.soundness_errors.len(),
            self.micros,
            self.is_ok(),
            self.notes.iter().map(|n| json_str(n)).collect::<Vec<_>>().join(","),
            if self.diagnostics.is_empty() { String::new() } else { format!(",\"diagnostics\":[{}]", self.diagnostics.iter().map(|d| json_str(d)).collect::<Vec<_>>().join(",")) }
        );
        out
    }
}

// @sace-calls location
/// The indented human lines of `note` (location, source line, hint).
fn report_note_lines(note: &SiteNote, out: &mut String) {
    if let Some(at) = note.location() {
        let _ = writeln!(out, "    at {at}");
        if let Some(text) = note.snippet.as_deref().map(str::trim_end).filter(|t| !t.trim().is_empty()) {
            let _ = writeln!(out, "    {:>5} | {}", note.line, text.trim_start());
        }
    }
    if let Some(hint) = &note.hint {
        let _ = writeln!(out, "    hint: {hint}");
    }
}

/// Where an obligation sits in the SAL source, and what to try when it stayed `UNKNOWN`
/// (diagnostic only: never part of a verdict, a cache entry or a facts file).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SiteNote {
    /// Source file of a multi-file module (`None`: the input module itself).
    pub file: Option<String>,
    /// 1-based line and column (`0`: unknown).
    pub line: u32,
    pub col: u32,
    /// The source line, when the caller has the text.
    pub snippet: Option<String>,
    /// Actionable SAL hint of an `UNKNOWN` verdict (see [`crate::hints`]).
    pub hint: Option<String>,
}

impl SiteNote {
    /// `file:line:col` (`line:col` without a file; `None` without a line).
    #[must_use]
    pub fn location(&self) -> Option<String> {
        (self.line > 0).then(|| match &self.file {
            Some(f) => format!("{f}:{}:{}", self.line, self.col),
            None => format!("{}:{}", self.line, self.col),
        })
    }
}

// @sace-calls json_str
/// The optional NDJSON fields of `note` (`file`, `line`, `col`, `hint`), each with a leading comma.
fn report_note_json(note: Option<&SiteNote>, include_hint: bool) -> String {
    let Some(n) = note else { return String::new() };
    let mut out = String::new();
    if let Some(f) = &n.file {
        let _ = write!(out, ",\"file\":{}", json_str(f));
    }
    if n.line > 0 {
        let _ = write!(out, ",\"line\":{},\"col\":{}", n.line, n.col);
    }
    if include_hint
        && let Some(h) = &n.hint
    {
        let _ = write!(out, ",\"hint\":{}", json_str(h));
    }
    out
}
