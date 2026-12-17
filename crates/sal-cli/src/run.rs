//! `sal run` / `sal bench` with `--proofs <facts> [--elide=smt]`: the entry is JIT-compiled
//! without the runtime checks the facts certify (`sal_codegen::jit::proofs`, the shared
//! `SAL-MIR` proof seam on Cranelift).
//!
//! Facts load through [`read_verified_facts`], fail-closed: an unsigned, tampered, forged or
//! foreign file elides nothing, and facts whose `FIR` hash no longer matches a function are
//! ignored for it. Without `--proofs` the JIT build is exactly the plain one.

use crate::flags::{ArgCursor, format_flag, read_verified_facts};
use sal_codegen::jit::{ClifProofs, CompiledModule, JitError, compile_module_native_for_entry, compile_module_native_with_proofs};
use sal_core::Module;
use std::process::ExitCode;

/// `sal run` arguments with `--proofs` / `--elide` taken out.
pub(crate) struct RunArgs {
    /// Positional arguments (`<path> <functionName> [intArgs...]`), in order.
    pub rest: Vec<String>,
    /// `--proofs <facts>`.
    pub proofs: Option<String>,
    /// `--elide=smt`: also elide on two-solver SMT facts.
    pub elide_smt: bool,
}

// @sace-calls next_arg
// @sace-calls value
// @sace-calls format_flag
/// Takes `--proofs <facts>` / `--proofs=<facts>` and `--elide=smt|certified` off `args`
/// (anywhere); every other argument, negative integers included, stays positional.
pub(crate) fn take_run_flags(args: &[String]) -> Result<RunArgs, ExitCode> {
    let mut out = RunArgs { rest: Vec::with_capacity(args.len()), proofs: None, elide_smt: false };
    let mut cur = ArgCursor::new(args);
    while let Some((flag, inline)) = cur.next_arg() {
        match (flag, inline) {
            ("--proofs", _) => {
                let path = cur.value(flag, inline).map_err(|_| {
                    eprintln!("error: `--proofs` requires a facts file (`sal prove --emit-facts`)");
                    ExitCode::FAILURE
                })?;
                out.proofs = Some(path.to_owned());
            }
            ("--elide", Some(mode @ ("smt" | "certified"))) => out.elide_smt = mode == "smt",
            ("--elide", _) => {
                eprintln!("error: `--elide` expects `--elide=smt` or `--elide=certified`");
                return Err(ExitCode::FAILURE);
            }
            _ => out.rest.push(format_flag(flag, inline)),
        }
    }
    if out.elide_smt && out.proofs.is_none() {
        eprintln!("note: `--elide` has no effect without `--proofs <facts>`");
    }
    Ok(out)
}

// @sace-calls read_verified_facts
// @sace-calls compile_module_native_for_entry
// @sace-calls compile_module_native_with_proofs
/// The JIT build of `fn_name` that `sal run` executes: plain, or with `--proofs` (after
/// printing what the verified facts elide, like `sal build --proofs`).
pub(crate) fn compile_for_run(module: &Module, fn_name: &str, args: &RunArgs) -> Result<CompiledModule, ExitCode> {
    let codegen_err = |e: JitError| {
        eprintln!("native codegen error: {e}");
        ExitCode::FAILURE
    };
    let Some(path) = &args.proofs else {
        return compile_module_native_for_entry(module, fn_name).map_err(codegen_err);
    };
    let Some(facts) = read_verified_facts(path)? else {
        crate::output::line!("  proved contract checks elided: none (facts signature verification failed)");
        crate::output::line!("  proved body checks elided: none (facts signature verification failed)");
        return compile_module_native_for_entry(module, fn_name).map_err(codegen_err);
    };
    let proofs = ClifProofs { facts: &facts, allow_smt: args.elide_smt };
    let (compiled, report) = compile_module_native_with_proofs(module, Some(&[fn_name]), Some(proofs)).map_err(codegen_err)?;
    for note in &report.contracts.notes {
        eprintln!("note: {note}");
    }
    let list = |v: &[String]| if v.is_empty() { "none".to_string() } else { v.join(", ") };
    crate::output::line!("  proved contract checks elided: {}", list(&report.contracts.elided));
    crate::output::line!("  proved body checks elided: {}", list(&report.body));
    Ok(compiled)
}

#[cfg(test)]
mod run_flag_tests {
    use super::take_run_flags;

    fn args(v: &[&str]) -> Vec<String> {
        v.iter().map(|s| (*s).to_string()).collect()
    }

    #[test]
    fn proofs_flags_are_taken_anywhere_and_positional_args_stay() -> Result<(), String> {
        let r = take_run_flags(&args(&["--proofs", "f.facts", "m.sal", "f", "-5", "--elide=smt"])).map_err(|_| "parse")?;
        assert_eq!(r.rest, args(&["m.sal", "f", "-5"]));
        assert_eq!(r.proofs.as_deref(), Some("f.facts"));
        assert!(r.elide_smt);
        let r = take_run_flags(&args(&["m.sal", "--proofs=a=b.facts", "f", "7", "--elide=certified"])).map_err(|_| "parse")?;
        assert_eq!((r.rest, r.proofs.as_deref(), r.elide_smt), (args(&["m.sal", "f", "7"]), Some("a=b.facts"), false));
        let plain = take_run_flags(&args(&["m.sal", "f", "1", "-2"])).map_err(|_| "parse")?;
        assert_eq!((plain.rest, plain.proofs, plain.elide_smt), (args(&["m.sal", "f", "1", "-2"]), None, false));
        assert!(take_run_flags(&args(&["m.sal", "f", "--proofs"])).is_err());
        assert!(take_run_flags(&args(&["--elide=bogus", "m.sal", "f"])).is_err());
        Ok(())
    }
}
