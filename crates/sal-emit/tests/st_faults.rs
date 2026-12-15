mod common;

use common::{TempDir, check_sal};
use sal_emit::{EmitError, EmitTarget, emit_module};
use std::fmt::Write as _;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

#[test]
fn checked_faults_stop_nested_calls_before_their_results_are_used() {
    let module = check_sal(
        "function quotient(leftOperand: Int, rightOperand: Int) returns Int do
           return leftOperand / rightOperand
         end
         function entry() returns Int do
           return quotient(1, 0) + quotient(2, 1)
         end",
    );
    let st = emit_module(&module, EmitTarget::St).expect("emit ST");
    let fault_parameters = "VAR_IN_OUT\n    SAL_FAULT : BOOL;\n    SAL_FAULT_CODE : DINT;\nEND_VAR";
    assert_eq!(st.matches(fault_parameters).count(), 4, "{st}");
    assert!(
        st.contains("SAL_DIV_LINT(leftOperand, rightOperand, SAL_FAULT, SAL_FAULT_CODE)"),
        "{st}"
    );
    assert!(st.contains("SAL_FAULT_CODE := 2;"), "{st}");
    let (_, entry) = st.split_once("FUNCTION entry : LINT").expect("entry");
    let (_, after_first_call) = entry
        .split_once("quotient(1, 0, SAL_FAULT, SAL_FAULT_CODE);")
        .expect("first call");
    assert!(
        after_first_call
            .trim_start()
            .starts_with("IF SAL_FAULT THEN RETURN; END_IF;"),
        "{st}"
    );
    assert!(
        after_first_call.contains("quotient(2, 1, SAL_FAULT, SAL_FAULT_CODE)"),
        "{st}"
    );
}

#[test]
fn checked_casts_and_loop_conditions_are_guarded_in_place() {
    let module = check_sal(
        "function narrow(value: Float) returns Int do
           return value as Int
         end
         function entry() returns Int do
           let mut value: Float = 2.5
           while narrow(value) > 0 and narrow(value) < 4
             value = value - 1.0
           end
           return 0
         end",
    );
    let st = emit_module(&module, EmitTarget::St).expect("emit ST");
    assert!(st.contains("SAL_LREAL_TO_LINT := TRUNC(v);"), "{st}");
    assert!(st.contains("SAL_FAULT_CODE := 3;"), "{st}");
    let (_, body) = st.split_once("WHILE TRUE DO").expect("loop");
    let (_, first) = body
        .split_once("narrow(value, SAL_FAULT, SAL_FAULT_CODE);")
        .expect("left operand");
    let (_, guarded) = first
        .split_once("IF SAL_FAULT THEN RETURN; END_IF;")
        .expect("guard");
    let (_, right) = guarded
        .split_once("IF SAL_TEMP_")
        .expect("conditional right operand");
    assert!(
        right.contains("narrow(value, SAL_FAULT, SAL_FAULT_CODE);"),
        "{st}"
    );
    assert!(right.contains("THEN EXIT; END_IF;"), "{st}");
}

#[test]
fn hoisted_calls_preserve_reads_before_edit_arguments_run() {
    let module = check_sal(
        "function bump(edit counter: Int) returns Int do
           counter = counter + 1
           return counter
         end
         function entry() returns Int do
           let mut counter: Int = 1
           return counter + bump(edit counter)
         end",
    );
    let st = emit_module(&module, EmitTarget::St).expect("emit ST");
    let (_, entry) = st.split_once("FUNCTION entry : LINT").expect("entry");
    let (before, after) = entry
        .split_once(" := bump(counter, SAL_FAULT, SAL_FAULT_CODE);")
        .expect("editing call");
    assert!(before.contains("SAL_TEMP_1 := counter;"), "{st}");
    assert!(
        after.contains("SAL_ADD_LINT(SAL_TEMP_1, SAL_TEMP_0, SAL_FAULT, SAL_FAULT_CODE)"),
        "{st}"
    );
}

#[test]
fn escapes_iec61131_reserved_identifiers_case_insensitively() {
    let module = check_sal(
        "record Step
           mid: Int
           exp: Int
           dt: Int
         end
         choice Action
           Left
           Right
           Exit
         end
         function exp(mid: Int, dt: Int, action: Action) returns Step do
           let mut step: Int = mid + dt
           let limit: Int = step + 1
           match action
             case Left
               step = limit
             case Right
               step = mid
             case Exit
               step = dt
           end
           return Step(mid: step, exp: limit, dt: dt)
         end
         function mid(edit rec: Step, min: Int, max: Int) returns Int do
           let len: Int = rec.mid + rec.exp + rec.dt
           let next: Step = exp(min, max, Left)
           rec.dt = next.dt
           return len + next.mid
         end",
    );
    let st = emit_module(&module, EmitTarget::St).expect("emit ST");
    assert!(st.contains("TYPE sal_Step :\nSTRUCT"), "{st}");
    assert!(st.contains("    sal_mid : LINT;"), "{st}");
    assert!(st.contains("    sal_exp : LINT;"), "{st}");
    assert!(st.contains("    sal_dt : LINT;"), "{st}");
    assert!(
        st.contains("TYPE sal_Action : (sal_Left, sal_Right, sal_Exit);"),
        "{st}"
    );
    assert!(st.contains("FUNCTION sal_exp : sal_Step"), "{st}");
    assert!(st.contains("    sal_action_1 : sal_Action;"), "{st}");
    assert!(st.contains("    sal_step_1 : LINT;"), "{st}");
    assert!(st.contains("    sal_limit : LINT;"), "{st}");
    assert!(st.contains("CASE sal_action_1 OF"), "{st}");
    assert!(st.contains("sal_Left:"), "{st}");
    assert!(st.contains("sal_exp.sal_mid := sal_step_1;"), "{st}");
    assert!(st.contains("FUNCTION sal_mid : LINT"), "{st}");
    assert!(st.contains("    sal_min : LINT;"), "{st}");
    assert!(st.contains("    sal_max : LINT;"), "{st}");
    assert!(st.contains("    sal_len : LINT;"), "{st}");
    assert!(
        st.contains("sal_exp(sal_min, sal_max, sal_Left, SAL_FAULT, SAL_FAULT_CODE)"),
        "{st}"
    );
    assert!(st.contains("rec.sal_dt := next.sal_dt;"), "{st}");
    assert!(st.contains("SAL_FAULT : BOOL;"), "{st}");
    assert!(st.contains("SAL_ADD_LINT("), "{st}");
}

#[test]
fn rejects_case_insensitive_st_identifier_collisions() {
    let local_collision = check_sal(
        "function entry(step: Int) returns Int do
           let sal_step: Int = step + 1
           return sal_step
         end",
    );
    assert!(matches!(
        emit_module(&local_collision, EmitTarget::St),
        Err(EmitError::Unsupported { target: "st", .. })
    ));

    let case_collision = check_sal(
        "function entry(foo: Int, Foo: Int) returns Int do
           return foo + Foo
         end",
    );
    assert!(matches!(
        emit_module(&case_collision, EmitTarget::St),
        Err(EmitError::Unsupported { target: "st", .. })
    ));

    let field_collision = check_sal(
        "record Pair
           dt: Int
           DT: Int
         end",
    );
    assert!(matches!(
        emit_module(&field_collision, EmitTarget::St),
        Err(EmitError::Unsupported { target: "st", .. })
    ));
}

fn locate_iec2c_and_headers() -> Option<(PathBuf, Option<PathBuf>, PathBuf)> {
    let mut bins: Vec<PathBuf> = std::env::var("SAL_IEC2C_BIN")
        .ok()
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .into_iter()
        .collect();
    bins.push(PathBuf::from("iec2c"));
    if let Ok(home) = std::env::var("HOME") {
        bins.push(PathBuf::from(home).join(".local/bin/iec2c"));
    }
    let iec2c = bins.into_iter().find(|bin| {
        ["-v", "-h"]
            .iter()
            .any(|a| Command::new(bin).arg(a).output().is_ok_and(|o| o.status.success()))
    })?;
    let mut libs = Vec::new();
    if let Ok(raw) = std::env::var("MATIEC_INCLUDE_PATH")
        && !raw.trim().is_empty()
    {
        let p = PathBuf::from(raw.trim());
        libs.push(p.clone());
        if let Some(par) = p.parent() {
            libs.push(par.to_path_buf());
        }
    }
    if let Some(dir) = iec2c.parent() {
        libs.push(dir.join("lib"));
        if let Some(root) = dir.parent() {
            libs.extend([root.join("lib/matiec"), root.join("share/matiec/lib")]);
        }
    }
    if let Ok(home) = std::env::var("HOME") {
        libs.push(PathBuf::from(home).join(".local/share/matiec/lib"));
    }
    libs.extend([
        PathBuf::from("/usr/share/matiec/lib"),
        PathBuf::from("/usr/local/share/matiec/lib"),
    ]);
    let lib_dir = libs.into_iter().find(|d| d.join("ieclib.txt").is_file());
    let c_inc = lib_dir
        .as_ref()
        .and_then(|d| [d.join("C"), d.clone()].into_iter().find(|p| p.join("iec_std_lib.h").is_file()))
        .or_else(|| {
            ["/usr/share/matiec/lib/C", "/usr/local/share/matiec/lib/C"]
                .into_iter()
                .map(PathBuf::from)
                .find(|p| p.join("iec_std_lib.h").is_file())
        })?;
    Some((iec2c, lib_dir, c_inc))
}

fn find_matiec_c_fn(source: &str, st_name: &str) -> Option<String> {
    source.lines().find_map(|line| {
        let decl = line.trim_start().strip_prefix("static ").unwrap_or(line.trim_start());
        let (ty, rest) = decl.split_once(char::is_whitespace)?;
        if !matches!(ty, "LINT" | "DINT" | "BOOL") {
            return None;
        }
        let cname = rest.split_once("(")?.0.trim();
        let base = cname.trim_start_matches("_").split("__").next()?;
        (base.eq_ignore_ascii_case(st_name)
            && cname.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_'))
        .then(|| cname.to_string())
    })
}

// @sace-calls locate_iec2c_and_headers find_matiec_c_fn
fn execute_st_contract_cases(st_src: &str, cases: &[(&str, i64, i32, i32)]) {
    let Some((iec2c, lib_dir, c_inc)) = locate_iec2c_and_headers() else { return; };
    if !Command::new("cc").arg("--version").output().is_ok_and(|o| o.status.success()) { return; }
    let dir = TempDir::new("st_contracts_exec");
    let (st_path, out_dir) = (dir.path().join("contracts.st"), dir.path().join("out"));
    fs::create_dir_all(&out_dir).expect("create iec2c output dir");
    fs::write(&st_path, st_src).expect("write ST source");
    let mut iec = Command::new(&iec2c);
    iec.args(["-f", "-l", "-p"]);
    if let Some(ref lib) = lib_dir { iec.arg("-I").arg(lib); }
    let iec_out = iec.arg("-T").arg(&out_dir).arg(&st_path).output().expect("run iec2c");
    assert!(iec_out.status.success(), "iec2c failed:\n{}\n{}",
        String::from_utf8_lossy(&iec_out.stdout), String::from_utf8_lossy(&iec_out.stderr));
    let pous_c = fs::read_to_string(out_dir.join("POUS.c")).expect("read POUS.c");
    let pous_h = fs::read_to_string(out_dir.join("POUS.h")).unwrap_or_default();
    let std_hdr = fs::read_to_string(c_inc.join("iec_std_lib.h")).unwrap_or_default();
    let mut main_c = String::from("#include <stddef.h>\n#include <stdint.h>\n#include <stdio.h>\n#include \"iec_std_lib.h\"\n");
    if c_inc.join("accessor.h").is_file() { main_c.push_str("#include \"accessor.h\"\n"); }
    if !pous_h.is_empty() { main_c.push_str("#include \"POUS.h\"\n"); }
    main_c.push_str("#include \"POUS.c\"\n");
    if std_hdr.contains("__CURRENT_TIME") { main_c.push_str("TIME __CURRENT_TIME = {0, 0};\n"); }
    if pous_c.contains("__DEBUG") || pous_h.contains("__DEBUG") { main_c.push_str("BOOL __DEBUG = 0;\n"); }
    main_c.push_str("int main(void) {\n");
    for (idx, (st_fn, exp_val, exp_fault, exp_code)) in cases.iter().enumerate() {
        let c_fn = find_matiec_c_fn(&pous_h, st_fn).or_else(|| find_matiec_c_fn(&pous_c, st_fn))
            .unwrap_or_else(|| panic!("missing C symbol for `{st_fn}`"));
        let _ = writeln!(main_c,
            "    {{ BOOL eno = 0, fault = 0; DINT code = 0; long long val = (long long){c_fn}(1, &eno, &fault, &code); \
             if ((int)fault != {exp_fault} || (int)code != {exp_code} || ({exp_fault} == 0 && val != {exp_val}LL)) {{ \
             fprintf(stderr, \"case {idx} ({st_fn}): val=%lld fault=%d code=%ld\\n\", val, (int)fault, (long)code); return 1; }} }}");
    }
    main_c.push_str("    return 0;\n}\n");
    let (main_path, exe_path) = (out_dir.join("main.c"), out_dir.join("runner"));
    fs::write(&main_path, &main_c).expect("write main.c");
    let cc_out = Command::new("cc").args(["-O2", "-Werror=implicit-function-declaration"])
        .arg("-I").arg(&c_inc).arg("-I").arg(&out_dir).arg(&main_path).arg("-o").arg(&exe_path).arg("-lm")
        .output().expect("run cc");
    assert!(cc_out.status.success(), "cc -O2 failed:\n{}", String::from_utf8_lossy(&cc_out.stderr));
    let run_out = Command::new(&exe_path).output().expect("run ST binary");
    assert!(run_out.status.success(), "ST contract exec failed:\n{}", String::from_utf8_lossy(&run_out.stderr));
}

// @sace-calls execute_st_contract_cases
#[test]
fn runtime_contracts_enforce_requires_ensures_and_old_in_st() {
    let module = check_sal(
        "record Counter
           count: Int
         end
         function needPos(v: Int) returns Int
           requires v > 0
         do return v end
         function ensureNonNeg(flag: Int, v: Int) returns Int
           ensures result >= 0
         do
           if flag == 1
             return v
           end
           return v
         end
         function bumpOk(edit s: Counter) returns Unit
           ensures s.count == old(s.count) + 1
         do s.count = s.count + 1 end
         function bumpBad(edit s: Counter) returns Unit
           ensures s.count == old(s.count) + 1
         do s.count = s.count + 2 end
         function makeCounter(v: Int) returns Counter
           ensures result.count >= 0
         do return Counter(count: v) end
         function runReqPass() returns Int do return needPos(5) end
         function runReqFail() returns Int do return needPos(0) end
         function runEnsPass() returns Int do return ensureNonNeg(0, 7) end
         function runEnsFail() returns Int do return ensureNonNeg(0, -3) end
         function runEnsEarlyFail() returns Int do return ensureNonNeg(1, -1) end
         function runOldPass() returns Int do
           let mut c: Counter = Counter(count: 10)
           bumpOk(edit c)
           return c.count
         end
         function runOldFail() returns Int do
           let mut c: Counter = Counter(count: 10)
           bumpBad(edit c)
           return c.count
         end
         function runRecEnsPass() returns Int do
           let c: Counter = makeCounter(4)
           return c.count
         end
         function runRecEnsFail() returns Int do
           let c: Counter = makeCounter(-2)
           return c.count
         end",
    );
    let st = emit_module(&module, EmitTarget::St).expect("emit ST");
    let fn_body = |hdr: &str| {
        let (_, rest) = st.split_once(hdr).unwrap_or_else(|| panic!("missing {hdr}"));
        rest.split_once("END_FUNCTION").expect("END_FUNCTION").0
    };
    let need_pos = fn_body("FUNCTION needPos : LINT");
    assert!(need_pos.contains("SAL_FAULT : BOOL;") && need_pos.contains("SAL_FAULT_CODE : DINT;"));
    assert!(need_pos.contains("IF NOT ((v > 0)) THEN") && need_pos.contains("SAL_FAULT_CODE := 4;"));
    let ens_fn = fn_body("FUNCTION ensureNonNeg : LINT");
    assert!(ens_fn.contains("SAL_RES : LINT;"), "{ens_fn}");
    assert_eq!(ens_fn.matches("SAL_RES := v;").count(), 2, "{ens_fn}");
    assert_eq!(ens_fn.matches("IF NOT ((SAL_RES >= 0)) THEN").count(), 2, "{ens_fn}");
    assert_eq!(ens_fn.matches("ensureNonNeg := SAL_RES;").count(), 2, "{ens_fn}");
    let bump_ok = fn_body("FUNCTION bumpOk : BOOL");
    assert!(bump_ok.contains("SAL_OLD_0 : LINT;") && bump_ok.contains("SAL_OLD_0 := s.count;"));
    assert!(bump_ok.contains("SAL_FAULT_CODE := 4;"), "{bump_ok}");
    let mk_c = fn_body("FUNCTION makeCounter : Counter");
    assert!(mk_c.contains("SAL_RES : Counter;") && mk_c.contains("SAL_RES.count := v;"));
    assert!(mk_c.contains("IF NOT ((SAL_RES.count >= 0)) THEN") && mk_c.contains("makeCounter := SAL_RES;"));
    execute_st_contract_cases(&st, &[
        ("runReqPass", 5, 0, 0), ("runReqFail", 0, 1, 4),
        ("runEnsPass", 7, 0, 0), ("runEnsFail", 0, 1, 4), ("runEnsEarlyFail", 0, 1, 4),
        ("runOldPass", 11, 0, 0), ("runOldFail", 0, 1, 4),
        ("runRecEnsPass", 4, 0, 0), ("runRecEnsFail", 0, 1, 4),
    ]);
}

#[test]
fn escapes_auto_and_rejects_reserved_contract_names() {
    let auto_mod = check_sal(
        "record AutoBox\n  auto: Int\nend\n\
         function auto(v: Int) returns Int do\n  return v + 1\nend\n\
         function useAuto(v: Int) returns Int do\n  let AUTO: Int = auto(v)\n  return AUTO\nend",
    );
    let st = emit_module(&auto_mod, EmitTarget::St).expect("emit ST auto");
    assert!(st.contains("    sal_auto : LINT;"), "{st}");
    assert!(st.contains("FUNCTION sal_auto : LINT"), "{st}");
    assert!(st.contains("    sal_AUTO_1 : LINT;"), "{st}");
    for bad in ["SAL_RES", "SAL_OLD_0"] {
        let m = check_sal(&format!(
            "function bad(v: Int) returns Int do\n  let {bad}: Int = v\n  return {bad}\nend"
        ));
        assert!(matches!(emit_module(&m, EmitTarget::St), Err(EmitError::Unsupported { target: "st", .. })));
    }
}

#[test]
fn unit_return_with_ensures_emits_valid_st_and_enforces_contract() {
    let module = check_sal(
        "record UBox\n  v: Int\nend\n\
         function bumpUnitRet(edit b: UBox, bad: Int) returns Unit\n  ensures b.v > old(b.v)\ndo\n\
           if bad == 1\n    return Unit\n  end\n  b.v = b.v + 1\n  return Unit\nend\n\
         function runUnitRetPass() returns Int do\n  let mut b: UBox = UBox(v: 5)\n  bumpUnitRet(edit b, 0)\n  return b.v\nend\n\
         function runUnitRetFail() returns Int do\n  let mut b: UBox = UBox(v: 5)\n  bumpUnitRet(edit b, 1)\n  return b.v\nend",
    );
    let st = emit_module(&module, EmitTarget::St).expect("emit ST unit return");
    let (_, rest) = st.split_once("FUNCTION bumpUnitRet : BOOL").expect("bumpUnitRet");
    let body = rest.split_once("END_FUNCTION").expect("END_FUNCTION").0;
    assert!(!body.contains("SAL_RES"), "Unit return must not reference SAL_RES:\n{body}");
    assert!(body.contains("SAL_OLD_0 := b.v;") && body.contains("SAL_FAULT_CODE := 4;"), "{body}");
    execute_st_contract_cases(&st, &[("runUnitRetPass", 6, 0, 0), ("runUnitRetFail", 0, 1, 4)]);
}
