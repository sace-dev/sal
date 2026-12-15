//! Red-team regressions for `sal-prop`: deterministic boundary coverage on every seed, no
//! enumeration of overflowing domains, corruption-tolerant regression files, symlink refusal,
//! and SAL literal names that keep user underscores (only real mono mangling is stripped).

use sal_core::numeric::IntWidth;
use sal_prop::{
    CaseExecutor, ChoiceTape, ExecOutcome, LawStatus, PropConfig, PropLaw, PropShape, PropValue, RegressionStore,
    decode_words, format_sal_literal, run_law,
};

const FAIL: ExecOutcome = ExecOutcome::Fail { trap_code: Some(4), site_id: Some(0) };

struct Mock<F: FnMut(&[PropValue]) -> ExecOutcome> {
    shapes: Vec<PropShape>,
    law: F,
    calls: u64,
}

impl<F: FnMut(&[PropValue]) -> ExecOutcome> CaseExecutor for Mock<F> {
    fn run_law(&mut self, _law_name: &str, words: &[i64]) -> ExecOutcome {
        self.calls += 1;
        let values = decode_words(&self.shapes, words).unwrap_or_else(|| panic!("malformed words {words:?}"));
        (self.law)(&values)
    }
}

fn ints(names: &[&str], w: IntWidth) -> Vec<(String, PropShape)> {
    names.iter().map(|n| ((*n).to_string(), PropShape::Int(w))).collect()
}

fn int_of(v: &PropValue) -> i128 {
    match v {
        PropValue::Int(x, _) => *x,
        other => panic!("not an int: {other:?}"),
    }
}

#[test]
fn int64_boundaries_are_checked_deterministically_on_every_seed() {
    let one = ints(&["a"], IntWidth::Int64);
    let two = ints(&["a", "b"], IntWidth::Int64);
    let min = i128::from(i64::MIN);
    let max = i128::from(i64::MAX);
    for seed in 0..64u64 {
        let config = PropConfig { seed: Some(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15)), ..PropConfig::default() };
        let mut exec = Mock { shapes: vec![PropShape::Int(IntWidth::Int64)], law: |v: &[PropValue]| if int_of(&v[0]) == min { FAIL } else { ExecOutcome::Pass }, calls: 0 };
        let report = run_law(&mut exec, &PropLaw { name: "minI64", params: &one }, &config);
        assert!(matches!(&report.status, LawStatus::Failed(cx) if cx.values[0].1 == PropValue::Int(min, IntWidth::Int64)), "seed {seed}: {report:?}");
        let shapes = vec![PropShape::Int(IntWidth::Int64); 2];
        let mut exec = Mock { shapes, law: |v: &[PropValue]| if int_of(&v[0]) == 0 && int_of(&v[1]) == max { FAIL } else { ExecOutcome::Pass }, calls: 0 };
        let report = run_law(&mut exec, &PropLaw { name: "maxB", params: &two }, &config);
        assert!(matches!(report.status, LawStatus::Failed(_)), "seed {seed}: one parameter at MAX, the other 0: {report:?}");
    }
}

#[test]
fn overflowing_domain_is_sampled_not_enumerated() {
    let ps = ints(&["a", "b", "c"], IntWidth::Int64);
    let mut inner = Mock { shapes: vec![PropShape::Int(IntWidth::Int64); 3], law: |_: &[PropValue]| ExecOutcome::Pass, calls: 0 };
    let mut exec = LimitExec { inner: &mut inner, limit: 10_000 };
    let config = PropConfig { cases: 300, exhaustive_limit: u64::MAX, ..PropConfig::default() };
    let report = run_law(&mut exec, &PropLaw { name: "big", params: &ps }, &config);
    assert_eq!(report.status, LawStatus::Passed { cases: 300, discarded: 0 }, "2^192 values must never be enumerated");
    assert_eq!(inner.calls, 300);
}

/// Fails every call past `limit` (so an accidental enumeration ends instead of hanging).
struct LimitExec<'a, E: CaseExecutor> {
    inner: &'a mut E,
    limit: u64,
}

impl<E: CaseExecutor> CaseExecutor for LimitExec<'_, E> {
    fn run_law(&mut self, law_name: &str, words: &[i64]) -> ExecOutcome {
        if self.limit == 0 {
            return FAIL;
        }
        self.limit -= 1;
        self.inner.run_law(law_name, words)
    }
}

#[test]
fn corrupt_regression_lines_keep_the_valid_tapes() {
    let dir = std::env::temp_dir().join(format!("sal_prop_redteam_regress_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let ps = ints(&["x"], IntWidth::UInt64);
    let law = PropLaw { name: "big", params: &ps };
    let store = RegressionStore::new(&dir);
    store.save(&law, &ChoiceTape::from_draws(vec![5000])).unwrap_or_else(|e| panic!("save: {e}"));
    let path = store.path_for(&law);
    let mut bytes = std::fs::read(&path).unwrap_or_else(|e| panic!("read: {e}"));
    bytes.extend_from_slice(b"tape 1\xff2\ntape oops\ntape 7000\n");
    std::fs::write(&path, &bytes).unwrap_or_else(|e| panic!("write: {e}"));
    assert_eq!(store.load(&law), vec![ChoiceTape::from_draws(vec![5000]), ChoiceTape::from_draws(vec![7000])]);
    store.save(&law, &ChoiceTape::from_draws(vec![9])).unwrap_or_else(|e| panic!("save: {e}"));
    assert_eq!(store.load(&law).len(), 3);
    let names: Vec<String> = std::fs::read_dir(&dir).map(|d| d.filter_map(Result::ok).map(|e| e.file_name().to_string_lossy().into_owned()).collect()).unwrap_or_default();
    assert_eq!(names.len(), 1, "an atomic save leaves no temp files: {names:?}");
    let _ = std::fs::remove_dir_all(&dir);
}

#[cfg(unix)]
#[test]
fn regression_store_refuses_symlinked_files_and_dirs() {
    let dir = std::env::temp_dir().join(format!("sal_prop_redteam_symlink_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap_or_else(|e| panic!("mkdir: {e}"));
    let ps = ints(&["x"], IntWidth::UInt64);
    let law = PropLaw { name: "sym", params: &ps };
    let target = dir.join("outside.txt");
    std::fs::write(&target, "# sal-prop regressions\nlaw sym(x:UInt64)\ntape 42\n").unwrap_or_else(|e| panic!("write: {e}"));

    let store_dir = dir.join("store");
    std::fs::create_dir_all(&store_dir).unwrap_or_else(|e| panic!("mkdir: {e}"));
    let store = RegressionStore::new(&store_dir);
    std::os::unix::fs::symlink(&target, store.path_for(&law)).unwrap_or_else(|e| panic!("symlink: {e}"));
    assert!(store.load(&law).is_empty(), "symlinked entry must not be read");
    assert!(store.save(&law, &ChoiceTape::from_draws(vec![7])).is_err(), "symlinked entry must not be written");

    let link_dir = dir.join("link_store");
    std::os::unix::fs::symlink(&store_dir, &link_dir).unwrap_or_else(|e| panic!("symlink dir: {e}"));
    let link_store = RegressionStore::new(&link_dir);
    assert!(link_store.load(&law).is_empty(), "symlinked store dir must not be read");
    assert!(link_store.save(&law, &ChoiceTape::from_draws(vec![7])).is_err(), "symlinked store dir must not be written");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn literal_names_keep_user_underscores_and_strip_only_mangling() {
    let one = |name: &str| PropValue::Record(name.into(), vec![("v".into(), PropValue::Int(1, IntWidth::UInt8))]);
    assert_eq!(format_sal_literal(&one("Auth_Level")), "Auth_Level(v: 1)");
    assert_eq!(format_sal_literal(&one("Pair_LInt_SBool_R")), "Pair(v: 1)");
    assert_eq!(format_sal_literal(&one("Auth_uLevel_LInt_R")), "Auth_Level(v: 1)");
    assert_eq!(format_sal_literal(&one("geo::Point")), "Point(v: 1)");
    assert_eq!(format_sal_literal(&PropValue::Choice("Login".into(), "Bad_Login".into(), 0, vec![])), "Bad_Login");
    assert_eq!(format_sal_literal(&PropValue::Choice("Login".into(), "Bad__Login".into(), 1, vec![])), "Bad__Login");
    let some = PropValue::Choice("__sal_opt_Bool".into(), "__sal_opt_Bool__Some".into(), 1, vec![("value".into(), PropValue::Bool(true))]);
    assert_eq!(format_sal_literal(&some), "Some(true)");
    let just = PropValue::Choice("Maybe_LInt_R".into(), "Maybe_LInt_R__Just".into(), 1, vec![("x".into(), PropValue::Int(3, IntWidth::Int64))]);
    assert_eq!(format_sal_literal(&just), "Just(x: 3)");
}
