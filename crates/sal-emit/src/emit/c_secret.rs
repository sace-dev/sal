//! C11 `Secret<T>` storage over `SAL-MIR` (SAL 1.1.4 §1.6): the fail-closed gate for secret
//! storage only the SAL heap runtime can scrub, and every `sal_volatile_zero` the C target
//! emits: by-value secret `read` choice parameters before every exit, a dead secret stack value
//! at its `Drop` (`c_fn::scrub_drop`), and (under `--fault=flag`) every secret local still in scope when a trap or a
//! fault poll leaves the function early.

#![forbid(unsafe_code)]

use super::c_fn::FnCx;
use super::c_ops::{TARGET, c_local, c_sizeof};
use super::c_runtime::CUses;
use super::super::{EmitError, unsupported};
use sal_mir::mir::secret_scrub::{ScrubOpPlan, drop_scrub, mir_expr_qual, scrub_plan};
use sal_mir::mir::{MirExpr, MirFunction, MirModule, MirPattern, MirPlace, MirStmt, MirType};
use sal_core::ast::ParamMode;
use std::fmt::Write as _;

/// Byte-wise `volatile` stores no C optimizer may delete, emitted once per translation unit that
/// scrubs a `Secret<T>` (SAL 1.1.4 §1.6).
const SAL_VOLATILE_ZERO: &str = "static void sal_volatile_zero(volatile unsigned char *p, size_t n) {\n    while (n--) { *p++ = 0; }\n}";

// @sace-calls c_bindings
/// Every `let` and `match` binding of `body` (nested blocks included), with its type.
fn c_bindings<'m>(body: &'m [MirStmt], out: &mut Vec<(&'m str, &'m MirType)>) {
    for stmt in body {
        match stmt {
            MirStmt::Let { name, ty, .. } => out.push((name, ty)),
            MirStmt::If { then_body, else_body, .. } => {
                c_bindings(then_body, out);
                c_bindings(else_body, out);
            }
            MirStmt::While { body, .. } | MirStmt::ForRange { body, .. } => c_bindings(body, out),
            MirStmt::Match { arms, .. } => {
                for arm in arms {
                    if let MirPattern::Variant { bindings, .. } = &arm.pattern {
                        out.extend(bindings.iter().map(|b| (b.local.as_str(), &b.ty)));
                    }
                    c_bindings(&arm.body, out);
                }
            }
            _ => {}
        }
    }
}

// @sace-calls c_bindings
// @sace-calls scrub_plan
// @sace-calls place_qual
// @sace-calls ret_qual
// @sace-calls calls_runtime
/// C11 links no SAL heap runtime, so it fails closed on any function whose result, parameters
/// or bindings hold `Secret` storage only that runtime scrubs (`String` / `Bytes` buffers, `Own`
/// boxes), whether or not a `Drop` of it is ever reached (`makeSecretStr() returns
/// Secret<String>`, `peekStr(s: Secret<String>)`).
pub fn c_secret_gate(m: &MirModule, f: &MirFunction) -> Result<(), EmitError> {
    let mut slots: Vec<(&str, &MirType)> = f.params.iter().map(|p| (p.name.as_str(), &p.ty)).collect();
    c_bindings(&f.body, &mut slots);
    let locals = slots.into_iter().map(|(n, ty)| (ty, m.scrubs.place_qual(&f.name, n, &[])));
    let mut all = std::iter::once((&f.ret, m.scrubs.ret_qual(&f.name))).chain(locals);
    if all.any(|(ty, q)| scrub_plan(m, ty, q).is_some_and(|t| ScrubOpPlan::new(&t, m.needs_drop(ty)).calls_runtime())) {
        return Err(unsupported(TARGET, format!("`Secret` String / Bytes buffers or `Own` boxes in function `{}`", f.name)));
    }
    Ok(())
}

// @sace-calls scrub_plan
// @sace-calls place_qual
// @sace-calls c_local
/// `sal_volatile_zero` of every by-value `read` choice parameter holding secret storage (`read`
/// records and arrays arrive by pointer and are never copied; scalars stay register values as
/// on every native backend): the callee's stack copy is scrubbed before every exit.
pub fn param_scrubs(m: &MirModule, f: &MirFunction, uses: &mut CUses) -> String {
    let mut out = String::new();
    for p in f.params.iter().filter(|p| p.mode == ParamMode::Read && matches!(p.ty, MirType::Choice(_))) {
        if (uses.native_header && p.ty.is_aggregate()) || scrub_plan(m, &p.ty, m.scrubs.place_qual(&f.name, &p.name, &[])).is_none() {
            continue;
        }
        uses.uses_memcpy = true;
        uses.p111_helpers.insert(SAL_VOLATILE_ZERO.to_string());
        let name = c_local(&p.name);
        let _ = write!(out, "sal_volatile_zero((volatile unsigned char *)&{name}, sizeof({name})); ");
    }
    out
}

impl FnCx<'_> {
    // @sace-calls place_str
    // @sace-calls c_sizeof
    /// `sal_volatile_zero` of the whole stack value at `place` (C struct layout need not match
    /// `SAL-MIR` offsets, and every byte of a dead value may be zeroed; an array place is its
    /// decayed address).
    pub fn zero_place(&mut self, place: &MirPlace) -> Result<String, EmitError> {
        let lhs = self.place_str(place);
        let (addr, size) = if matches!(place.ty, MirType::Array(..)) { (lhs, c_sizeof(&place.ty, self.uses)?) } else { (format!("&{lhs}"), format!("sizeof({lhs})")) };
        // `<string.h>` declares `size_t` for the helper.
        self.uses.uses_memcpy = true;
        self.uses.p111_helpers.insert(SAL_VOLATILE_ZERO.to_string());
        Ok(format!("sal_volatile_zero((volatile unsigned char *){addr}, {size});"))
    }

    // @sace-calls drop_scrub
    // @sace-calls calls_runtime
    /// `true` if the `let` / `match` binding `name` holds secret stack storage its `Drop` zeroes.
    pub fn is_secret_local(&self, name: &str, ty: &MirType) -> bool {
        let place = MirPlace { local: name.to_string(), fields: Vec::new(), ty: ty.clone() };
        !self.m.needs_drop(ty) && drop_scrub(self.m, self.fname, &place).is_some_and(|plan| !plan.calls_runtime())
    }

    // @sace-calls is_secret_local
    // @sace-calls zero_place
    /// Under `--fault=flag`, a just-declared local (or `match` binding) whose `Drop` would scrub
    /// it is zeroed by every trap and fault poll of the enclosing block (an early fault exit
    /// skips its `Drop`).
    pub fn note_secret_local(&mut self, name: &str, ty: &MirType) -> Result<(), EmitError> {
        if self.uses.fault_flag && self.is_secret_local(name, ty) {
            let line = self.zero_place(&MirPlace { local: name.to_string(), fields: Vec::new(), ty: ty.clone() })?;
            self.live.push(format!("{line} "));
        }
        Ok(())
    }

    // @sace-calls zero_place
    /// A `sal_tN` temporary just staged while a secret value is built (a hoisted operand or a
    /// constructor copy): every later trap and fault poll in its scope zeroes it (including the
    /// polls already rendered into `later`, the setup chunks after its declaration), and so does
    /// the normal path once the value is bound.
    pub fn note_secret_temp(&mut self, tmp: &str, ty: &MirType, later: &mut [String]) -> Result<(), EmitError> {
        if self.secret_temps.is_none() || *ty == MirType::Unit {
            return Ok(());
        }
        let line = self.zero_place(&MirPlace { local: tmp.to_string(), fields: Vec::new(), ty: ty.clone() })?;
        if self.uses.fault_flag {
            self.live.push(format!("{line} "));
            for chunk in later.iter_mut() {
                *chunk = chunk.replace("if (sal_fault) { ", &format!("if (sal_fault) {{ {line} "));
            }
        }
        if let Some(temps) = &mut self.secret_temps {
            temps.push(line);
        }
        Ok(())
    }

    /// The normal-path scrubs of the temporaries staged for the secret value just bound.
    pub fn scrub_secret_temps(&mut self, pad: &str, out: &mut String) {
        for line in self.secret_temps.take().unwrap_or_default() {
            let _ = writeln!(out, "{pad}{line}");
        }
    }

    // @sace-calls ret_qual
    // @sace-calls value
    // @sace-calls fresh
    /// `return e`: a secret result's staging temporaries and the secret parameter copies are
    /// zeroed after the value is copied out (into a fresh temporary) and before the return.
    pub fn return_value(&mut self, e: &MirExpr, pad: &str, out: &mut String) -> Result<(), EmitError> {
        self.secret_temps = self.m.scrubs.ret_qual(self.fname).has_secret().then(Vec::new);
        let v = self.value(e, out, pad)?;
        let temps = self.secret_temps.take().unwrap_or_default().iter().fold(String::new(), |acc, l| acc + l + " ");
        if self.exit_scrub.is_empty() && temps.is_empty() {
            let _ = writeln!(out, "{pad}return {v};");
        } else {
            let t = self.fresh();
            let _ = writeln!(out, "{pad}{} {t} = {v}; {temps}{}return {t};", self.ret_ty, self.exit_scrub);
        }
        Ok(())
    }

    // @sace-calls mir_expr_qual
    // @sace-calls has_secret
    /// `true` if the `match` scrutinee `e` evaluates to a secret-qualified value.
    pub fn secret_value(&self, e: &MirExpr) -> bool {
        mir_expr_qual(self.m, self.fname, e).has_secret()
    }
}
