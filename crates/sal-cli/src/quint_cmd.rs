//! `sal emit quint [--module <name>] [--int-domain=<lo>..=<hi>] [--entry <fn>]... [-o out.qnt]
//! <file.sal>`: direct `FIR` -> Quint extraction (see `sal_codegen::emit::emit_quint`).
//!
//! The main Quint module is named after `--module`, else the `-o` file's stem, else the single
//! input file's stem, so `quint run <stem>.qnt` resolves it without `--main`. A module with
//! `init` / `step` / `inv` also gets a state-machine harness whose integer action payloads
//! range over `--int-domain` (default `-3..=3`). Unsupported constructs fail closed with
//! `emit error: target `quint` does not support ...`.

#![warn(clippy::pedantic)]

use crate::flags::{ArgCursor, format_flag, require_inputs};
use crate::load_and_check;
use sal_codegen::EmitTarget;
use sal_codegen::emit::{QuintEmitOptions, core_target, emit_quint_from_module, quint_module_name};
use std::path::Path;
use std::process::ExitCode;

const QUINT_USAGE: &str = "usage: sal emit quint [--module <name>] [--int-domain=<lo>..=<hi>] [--entry <fn>]... [-o out.qnt] <path>...";

#[derive(Debug, Default, PartialEq, Eq)]
struct QuintRequest {
    entries: Vec<String>,
    module: Option<String>,
    int_domain: Option<(i64, i64)>,
    out: Option<String>,
    input: Vec<String>,
}

/// `<lo>..=<hi>` (inclusive, `lo <= hi`).
fn quint_int_domain(raw: &str) -> Result<(i64, i64), String> {
    let bad = || format!("`--int-domain` expects `<lo>..=<hi>` with lo <= hi, got `{raw}`");
    let (lo, hi) = raw.split_once("..=").ok_or_else(bad)?;
    let (lo, hi): (i64, i64) = (lo.trim().parse().map_err(|_| bad())?, hi.trim().parse().map_err(|_| bad())?);
    if lo > hi {
        return Err(bad());
    }
    Ok((lo, hi))
}

// @sace-calls quint_int_domain
// @sace-calls take_entry
// @sace-calls value
fn quint_flags(args: &[String]) -> Result<QuintRequest, String> {
    let mut req = QuintRequest::default();
    let mut cur = ArgCursor::new(args);
    while let Some((flag, inline)) = cur.next_arg() {
        if cur.take_entry(flag, inline, &mut req.entries)? {
            continue;
        }
        match flag {
            "-o" => req.out = Some(cur.value(flag, inline)?.to_owned()),
            "--module" => req.module = Some(cur.value(flag, inline)?.to_owned()),
            "--int-domain" => req.int_domain = Some(quint_int_domain(cur.value(flag, inline)?)?),
            other if other.starts_with('-') => return Err(format!("unknown `sal emit quint` flag `{}`", format_flag(other, inline))),
            path => req.input.push(path.to_owned()),
        }
    }
    Ok(req)
}

/// The main module: `--module`, else the stem of `-o`, else of the single input file.
fn quint_main_module(req: &QuintRequest) -> String {
    if let Some(m) = &req.module {
        return m.clone();
    }
    match (&req.out, req.input.as_slice()) {
        (Some(out), _) => quint_module_name(out),
        (None, [path]) if Path::new(path).is_file() => quint_module_name(path),
        _ => QuintEmitOptions::default().module,
    }
}

/// Writes `source` to `out` (creating its directory), or prints it.
fn quint_write(out: Option<&str>, source: &str) -> Result<(), String> {
    let Some(out) = out else {
        crate::output::write(format_args!("{source}"));
        return Ok(());
    };
    let dir = Path::new(out).parent().filter(|p| !p.as_os_str().is_empty());
    dir.map_or(Ok(()), std::fs::create_dir_all).and_then(|()| std::fs::write(out, source)).map_err(|e| format!("cannot write {out}: {e}"))
}

/// `sal emit quint ...` (arguments after `quint`).
// @sace-calls quint_flags
// @sace-calls quint_main_module
// @sace-calls quint_write
// @sace-calls require_inputs
// @sace-calls core_target
pub(crate) fn cmd_emit_quint(args: &[String]) -> ExitCode {
    let req = match quint_flags(args) {
        Ok(req) => req,
        Err(e) => {
            eprintln!("{e}");
            return ExitCode::FAILURE;
        }
    };
    if require_inputs(&req.input, Some(QUINT_USAGE)).is_err() {
        return ExitCode::FAILURE;
    }
    let Ok(crate::source::Loaded { module, .. }) = load_and_check(&req.input) else { return ExitCode::FAILURE };
    let module = sal_core::resolve_module_for_target_cow(&module, core_target(EmitTarget::Quint));
    let source = match req.input.as_slice() {
        [path] => path.replace(['\r', '\n'], " "),
        _ => "<multiple inputs>".to_string(),
    };
    let defaults = QuintEmitOptions::default();
    let opts = QuintEmitOptions { module: quint_main_module(&req), source, int_domain: req.int_domain.unwrap_or(defaults.int_domain) };
    let entries: Vec<&str> = req.entries.iter().map(String::as_str).collect();
    let emitted = emit_quint_from_module(&module, (!entries.is_empty()).then_some(entries.as_slice()), &opts);
    match emitted.map_err(|e| format!("emit error: {e}")).and_then(|src| quint_write(req.out.as_deref(), &src)) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("{e}");
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{QuintRequest, quint_flags, quint_int_domain, quint_main_module};

    fn args(xs: &[&str]) -> Vec<String> {
        xs.iter().map(|s| (*s).to_string()).collect()
    }

    #[test]
    fn quint_flags_parse_and_reject() {
        let req = quint_flags(&args(&["--entry", "step", "--module=ring", "--int-domain=-2..=5", "-o", "out/r.qnt", "r.sal"]));
        let want = QuintRequest {
            entries: vec!["step".into()],
            module: Some("ring".into()),
            int_domain: Some((-2, 5)),
            out: Some("out/r.qnt".into()),
            input: vec!["r.sal".into()],
        };
        assert_eq!(req, Ok(want));
        assert!(quint_flags(&args(&["--prove", "r.sal"])).is_err_and(|e| e.contains("unknown `sal emit quint` flag `--prove`")));
        for bad in ["3..=1", "1..4", "a..=2", ""] {
            assert!(quint_int_domain(bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn quint_main_module_prefers_flag_then_output_stem() {
        let mut req = QuintRequest { out: Some("models/ring-buffer.qnt".into()), ..QuintRequest::default() };
        assert_eq!(quint_main_module(&req), "ring_buffer");
        req.module = Some("vault".into());
        assert_eq!(quint_main_module(&req), "vault");
        assert_eq!(quint_main_module(&QuintRequest::default()), "sal_model");
    }
}
