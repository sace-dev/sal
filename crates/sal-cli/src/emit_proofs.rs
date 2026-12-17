//! `sal emit <target> --proofs <facts> [--elide=smt|certified]`: source emission that drops the
//! runtime checks `sal prove --emit-facts` proved, through the same HMAC-verified facts loader
//! as `sal build` and `sal run` ([`read_verified_facts`]; flags taken off by
//! [`crate::run::take_run_flags`]). A tampered, forged or foreign facts file elides nothing;
//! stale facts (any edit to a function or a transitive callee) elide nothing for that function.
//! Every source emitter that consumes certified proofs (`C`, `Wgsl`, `St`, `Rust`, `Swift`,
//! `Kotlin` and `Js`, through [`emit_module_with_proofs`]) drops the checks proved for its own
//! target; C11 and WGSL also report what they elided, the others elide silently, and targets
//! that do not consume proofs (`Glsl`, `Lean`, `Quint`) keep every check. The report goes to
//! stderr, so stdout stays exactly the emitted source.

use crate::flags::read_verified_facts;
use crate::run::RunArgs;
use sal_codegen::emit::{CAbi, CEmitOptions, EmitError, EmitProofs, ProvedEmit, emit_c_with_abi, emit_c_with_proofs, emit_module_with_proofs, emit_wgsl_with_proofs};
use sal_codegen::{EmitTarget, emit_module};
use sal_core::Module;
use std::process::ExitCode;

/// Prints what `out` elided (stderr only).
fn report(out: &ProvedEmit) {
    let list = |items: &[String]| if items.is_empty() { "none".to_string() } else { items.join(", ") };
    for n in &out.notes {
        eprintln!("note: {n}");
    }
    eprintln!("  proved contract checks elided: {}", list(&out.elided));
    eprintln!("  proved body checks elided: {}", list(&out.body));
    let total: Vec<String> = out.total.iter().cloned().collect();
    let all = if out.all_total { " (all functions total: no checked helpers or trap stubs)" } else { "" };
    eprintln!("  proved-total functions: {}{all}", list(&total));
}

// @sace-calls read_verified_facts
// @sace-calls report
// @sace-calls emit_c_with_abi
// @sace-calls emit_c_with_proofs
// @sace-calls emit_wgsl_with_proofs
// @sace-calls emit_module_with_proofs
// @sace-calls emit_module
/// Emits `module` for `target` (`c`: the C options when a C-only flag was given), dropping the
/// checks the verified `--proofs` facts of `flags` prove. Emission errors are printed here.
pub(crate) fn emit_target_source(module: &Module, target: EmitTarget, c: Option<(CEmitOptions, CAbi)>, flags: &RunArgs) -> Result<String, ExitCode> {
    let fail = |e: EmitError| {
        eprintln!("emit error: {e}");
        ExitCode::FAILURE
    };
    let plain = || match c {
        Some((opts, abi)) => emit_c_with_abi(module, opts, abi),
        None => emit_module(module, target),
    };
    let Some(path) = &flags.proofs else { return plain().map_err(fail) };
    let Some(facts) = read_verified_facts(path)? else {
        eprintln!("  proved contract checks elided: none (facts signature verification failed)");
        eprintln!("  proved body checks elided: none (facts signature verification failed)");
        return plain().map_err(fail);
    };
    let proofs = EmitProofs { facts: &facts, entries: None, allow_smt: flags.elide_smt };
    let out = match target {
        EmitTarget::C => {
            let (opts, abi) = c.unwrap_or_default();
            emit_c_with_proofs(module, opts, abi, &proofs)
        }
        EmitTarget::Wgsl => emit_wgsl_with_proofs(module, &facts, flags.elide_smt),
        _ => return emit_module_with_proofs(module, target, &proofs).map_err(fail),
    }
    .map_err(fail)?;
    report(&out);
    Ok(out.code)
}

#[cfg(test)]
mod tests {
    use super::*;

    const SRC: &str = "function addOne(x: Int32) returns Int32\nrequires x >= 0 and x <= 100\ndo return x + 1 end\n";

    #[test]
    fn plain_emit_without_proofs_and_unreadable_facts_fail() -> Result<(), String> {
        let module = sal_core::parse_module(SRC).map_err(|e| e.to_string())?;
        sal_core::check_module(&module).map_err(|e| e.to_string())?;
        let args = |raw: &[&str]| crate::run::take_run_flags(&raw.iter().map(|s| (*s).to_owned()).collect::<Vec<_>>()).map_err(|e| format!("{e:?}"));
        let none = args(&["x.sal"])?;
        for target in [EmitTarget::C, EmitTarget::Rust, EmitTarget::St] {
            let code = emit_target_source(&module, target, None, &none).map_err(|e| format!("{e:?}"))?;
            assert_eq!(code, emit_module(&module, target).map_err(|e| e.to_string())?);
        }
        let header = (CEmitOptions { emit_header: true, ..CEmitOptions::default() }, CAbi::Auto);
        let hdr = emit_target_source(&module, EmitTarget::C, Some(header), &none).map_err(|e| format!("{e:?}"))?;
        assert!(hdr.contains("#pragma once"), "{hdr}");
        let missing = args(&["--proofs", "/nonexistent/sal/c11.facts", "x.sal"])?;
        assert!(emit_target_source(&module, EmitTarget::C, None, &missing).is_err(), "an unreadable facts file is an error");
        Ok(())
    }
}
