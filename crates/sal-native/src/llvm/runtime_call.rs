//! `sal_rt_*` runtime calls in LLVM IR. Every runtime symbol is declared, and called, with the
//! C signature of its `RT_MANIFEST` entry ([`sal_mir::rt_manifest`]), so no LLVM call site
//! states an arity or a type of its own (`FnEmitter::rt_call` forwards here too). A call that names no manifest symbol, or passes the
//! wrong number of arguments, targets an undeclared `@"<symbol>.rt_manifest_mismatch"`: the
//! module then fails to compile instead of miscalling the runtime.

use super::FnEmitter;
use crate::llvm::global;
use sal_mir::rt_manifest::{RtSymbolSpec, RtTy, rt_symbol};

/// LLVM IR type of a C-ABI runtime type.
const fn ll_rt_ty(ty: RtTy) -> &'static str {
    match ty {
        RtTy::I64 => "i64",
        RtTy::Ptr => "ptr",
        RtTy::F64 => "double",
        RtTy::Void => "void",
    }
}

// @sace-calls ll_rt_ty
/// `(return type, parameter types)` of `spec` in LLVM IR.
fn ll_rt_sig(spec: &RtSymbolSpec) -> (&'static str, Vec<&'static str>) {
    (ll_rt_ty(spec.ret), spec.params.iter().map(|&t| ll_rt_ty(t)).collect())
}

impl FnEmitter<'_> {
    // @sace-calls rt_symbol
    // @sace-calls ll_rt_sig
    // @sace-calls declare
    // @sace-calls assign
    // @sace-calls emit
    /// Call the `sal_rt_*` runtime `symbol` on the `i64` / `ptr` / `double` operands `args`
    /// with its `RT_MANIFEST` signature, declared on first use; returns the result (`0` for
    /// `void`).
    pub fn rt(&mut self, symbol: &str, args: &[String]) -> String {
        let Some(spec) = rt_symbol(symbol).filter(|s| s.params.len() == args.len()) else {
            let vals: Vec<String> = args.iter().map(|v| format!("i64 {v}")).collect();
            let bad = global(&format!("{symbol}.rt_manifest_mismatch"));
            return self.assign(&format!("call i64 {bad}({})", vals.join(", ")));
        };
        let (ret, tys) = ll_rt_sig(spec);
        self.st.declare(symbol, ret, &tys.join(", "));
        let vals: Vec<String> = tys.iter().zip(args).map(|(t, v)| format!("{t} {v}")).collect();
        let call = format!("call {ret} {}({})", global(symbol), vals.join(", "));
        if spec.ret == RtTy::Void {
            self.emit(&call);
            return "0".to_string();
        }
        self.assign(&call)
    }
}

#[cfg(test)]
mod runtime_call_tests {
    use super::{ll_rt_sig, ll_rt_ty};
    use crate::llvm::global;
    use sal_mir::rt_manifest::{RT_MANIFEST, RtTy, rt_symbol};

    /// `UInt64` / `Float` <-> `Decimal` round trips: the `ptr` and `double` runtime signatures.
    const SRC: &str = "function mix(x: UInt64, f: Float) returns Float\ndo\n  let a: Decimal = x as Decimal\n  let b: Decimal = f as Decimal\n  let c: Decimal = (1.5 as Decimal) + a + b\n  return c as Float\nend\n";

    #[test]
    fn every_manifest_type_has_one_llvm_spelling() {
        let all = [RtTy::I64, RtTy::Ptr, RtTy::F64, RtTy::Void];
        let spelled: std::collections::BTreeSet<&str> = all.iter().map(|&t| ll_rt_ty(t)).collect();
        assert_eq!(spelled.len(), all.len());
        for spec in RT_MANIFEST {
            let (_, params) = ll_rt_sig(spec);
            assert_eq!(params.len(), spec.params.len(), "{}", spec.name);
            assert!(!params.contains(&"void"), "{}", spec.name);
        }
    }

    // @sace-calls ll_rt_sig
    /// Every `sal_rt_*` declaration of an emitted module is exactly its `RT_MANIFEST` signature.
    #[test]
    fn emitted_runtime_declarations_follow_the_manifest() -> Result<(), String> {
        let module = sal_core::parse_module(SRC).map_err(|e| e.to_string())?;
        sal_core::check_module(&module).map_err(|e| e.to_string())?;
        let ir = crate::llvm::emit_module_llvm_ir(&module, None).map_err(|e| e.to_string())?;
        let mut declared = Vec::new();
        for spec in RT_MANIFEST {
            let (ret, params) = ll_rt_sig(spec);
            let want = format!("declare {ret} {}({}) nounwind", global(spec.name), params.join(", "));
            let prefix = format!("declare {ret} {}(", global(spec.name));
            if ir.lines().any(|l| l.contains(&format!("{}(", global(spec.name))) && l.starts_with("declare")) {
                assert!(ir.lines().any(|l| l == want), "{} declared as {:?}", spec.name, ir.lines().find(|l| l.contains(&prefix)));
                declared.push(spec.name);
            }
        }
        for name in ["sal_rt_dec_from_u64", "sal_rt_dec_from_f64", "sal_rt_dec_to_f64", "sal_rt_dec_add"] {
            assert!(declared.contains(&name), "{name} not declared in:\n{ir}");
        }
        assert_eq!(rt_symbol("sal_rt_dec_to_f64").map(ll_rt_sig), Some(("double", vec!["i64"])));
        assert!(!ir.contains("rt_manifest_mismatch"));
        Ok(())
    }
}
