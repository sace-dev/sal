//! Wave 2.5: the WebAssembly `Map` / `Set` / `SAL-7` keyed heap helpers, differentially checked
//! op by op against the native runtime (`sal_rt_map_*`, `sal_rt_set_*`, `sal_rt_*_words`): every
//! result, the sticky trap code after every op, and `sal_rt_live_allocations` must match.
//! Handles are compared by role (the `H[i]` table on the JS side), never by numeric id.

use common::{lock_and_reset, node_available, run_node_wasm};
use sal_native::runtime::{
    sal_rt_live_allocations, sal_rt_map_clone, sal_rt_map_drop, sal_rt_map_get, sal_rt_map_get_words, sal_rt_map_has,
    sal_rt_map_has_words, sal_rt_map_key_at, sal_rt_map_key_at_words, sal_rt_map_len, sal_rt_map_new, sal_rt_map_new_words,
    sal_rt_map_rc, sal_rt_map_remove, sal_rt_map_remove_words, sal_rt_map_set, sal_rt_map_set_words, sal_rt_map_val_at,
    sal_rt_map_val_at_words, sal_rt_set_clone, sal_rt_set_contains, sal_rt_set_contains_words, sal_rt_set_drop,
    sal_rt_set_get_at, sal_rt_set_get_at_words, sal_rt_set_insert, sal_rt_set_insert_words, sal_rt_set_len, sal_rt_set_new,
    sal_rt_set_new_words, sal_rt_set_rc, sal_rt_set_remove, sal_rt_set_remove_words, sal_rt_take_arith_error,
    sal_rt_words_clone, sal_rt_words_drop, sal_rt_words_len, sal_rt_words_rc,
};
use sal_native::wasm::compile_heap_probe_module;
use std::fmt::Write as _;
use std::ptr::null;

mod common;

#[path = "wasm_heap_map_set/jit.rs"]
mod jit;

const PRELUDE: &str = r"
const H = [];
const T = () => e.__sal_rt_take_arith_error();
const LA = () => e.__sal_rt_live_allocations();
const eq = (l, g, w) => { if (g !== w) throw new Error(l + ': got ' + g + ', want ' + w); };
const W = (a, ws) => { const v = new BigInt64Array(e.memory.buffer); ws.forEach((x, i) => { v[a / 8 + i] = x; }); return a; };
const K = (a, ks) => { const v = new Uint8Array(e.memory.buffer); ks.forEach((x, i) => { v[a + i] = x; }); return a; };
const R = (a, n) => Array.from(new BigInt64Array(e.memory.buffer, a, n)).join(',');
";

/// Every helper the probes export.
const HELPERS: &[&str] = &[
    "__sal_rt_take_arith_error", "__sal_rt_live_allocations",
    "__sal_rt_map_new", "__sal_rt_map_clone", "__sal_rt_map_drop", "__sal_rt_map_rc", "__sal_rt_map_set",
    "__sal_rt_map_get", "__sal_rt_map_has", "__sal_rt_map_len", "__sal_rt_map_remove", "__sal_rt_map_key_at",
    "__sal_rt_map_val_at", "__sal_rt_set_new", "__sal_rt_set_clone", "__sal_rt_set_drop", "__sal_rt_set_rc",
    "__sal_rt_set_insert", "__sal_rt_set_contains", "__sal_rt_set_remove", "__sal_rt_set_len", "__sal_rt_set_get_at",
    "__sal_rt_map_new_words", "__sal_rt_map_set_words", "__sal_rt_map_get_words", "__sal_rt_map_has_words",
    "__sal_rt_map_remove_words", "__sal_rt_map_key_at_words", "__sal_rt_map_val_at_words", "__sal_rt_set_new_words",
    "__sal_rt_set_insert_words", "__sal_rt_set_contains_words", "__sal_rt_set_remove_words",
    "__sal_rt_set_get_at_words", "__sal_rt_words_clone", "__sal_rt_words_drop", "__sal_rt_words_rc",
    "__sal_rt_words_len",
];

/// Linear-memory scratch addresses (inside the idle shadow stack) for words arguments.
const KEY: u32 = 1024;

const VAL: u32 = 2048;
const KINDS: u32 = 3072;
const OUT: u32 = 4096;

/// A word argument: a literal, or the handle in slot `H[i]`.
#[derive(Clone, Copy)]
enum Wd {
    L(i64),
    H(usize),
}

/// The JS script under construction and the native handle of every `H[i]` role.
struct Diff {
    js: String,
    hs: Vec<i64>,
}

impl Diff {
    fn new() -> Self {
        let _ = sal_rt_take_arith_error();
        Self { js: PRELUDE.to_string(), hs: Vec::new() }
    }

    fn h(&self, i: usize) -> i64 {
        self.hs[i]
    }

    /// Asserts `expr` (JS) equals `native`, then the sticky trap code and live allocations.
    fn check(&mut self, label: &str, expr: &str, native: i64) {
        let code = sal_rt_take_arith_error();
        let live = sal_rt_live_allocations();
        let _ = writeln!(self.js, "eq({label:?}, {expr}, {native}n); eq({:?}, T(), {code}n); eq({:?}, LA(), {live}n);", format!("{label} trap"), format!("{label} live"));
    }

    /// Records a handle-returning op as role `H[len]` (null-ness must agree).
    fn handle(&mut self, label: &str, expr: &str, native: i64) -> usize {
        let code = sal_rt_take_arith_error();
        let live = sal_rt_live_allocations();
        let null = native == 0;
        let _ = writeln!(self.js, "H.push({expr}); eq({label:?}, H[H.length - 1] === 0n, {null}); eq({:?}, T(), {code}n); eq({:?}, LA(), {live}n);", format!("{label} trap"), format!("{label} live"));
        self.hs.push(native);
        self.hs.len() - 1
    }

    /// JS `e.<name>(H[h], <rest>)`.
    fn call(name: &str, h: &str, rest: &[String]) -> String {
        let mut args = vec![h.to_string()];
        args.extend(rest.iter().cloned());
        format!("e.__sal_rt_{name}({})", args.join(", "))
    }

    fn hjs(i: usize) -> String {
        format!("H[{i}]")
    }

    /// `W(addr, [...])` and the native words.
    fn words(&self, addr: u32, ws: &[Wd]) -> (String, Vec<i64>) {
        let js: Vec<String> = ws.iter().map(|w| match w { Wd::L(v) => format!("{v}n"), Wd::H(i) => format!("H[{i}]") }).collect();
        let nat = ws.iter().map(|w| match w { Wd::L(v) => *v, Wd::H(i) => self.h(*i) }).collect();
        (format!("W({addr}, [{}])", js.join(", ")), nat)
    }

    /// Asserts the `n` words at `OUT` equal `want` (only after a successful native read).
    fn out(&mut self, label: &str, want: &[i64]) {
        let w: Vec<String> = want.iter().map(ToString::to_string).collect();
        let _ = writeln!(self.js, "eq({:?}, R({OUT}, {}), {:?});", format!("{label} out"), want.len(), w.join(","));
    }

    fn run(self) {
        let bytes = compile_heap_probe_module(HELPERS, 64).expect("keyed probe");
        if node_available() {
            run_node_wasm(&bytes, &self.js);
        }
    }
}

fn kinds_js(ks: Option<&[u8]>) -> String {
    ks.map_or_else(|| "0".to_string(), |k| format!("K({KINDS}, [{}])", k.iter().map(ToString::to_string).collect::<Vec<_>>().join(", ")))
}

/// Single-word map script: inserts / overwrites / growth / lookups / ordered positions /
/// removal / copy-on-write clones / stale and null handles, all checked against native.
fn map_ops(d: &mut Diff) {
    let m = d.handle("map new", "e.__sal_rt_map_new()", sal_rt_map_new());
    let mut keys: Vec<i64> = (0..60_i64).map(|i| (i * 7919) % 97 - 48).collect();
    keys.extend([i64::MIN, i64::MAX, 0, -1]);
    for (i, &k) in keys.iter().enumerate() {
        let v = i64::try_from(i).unwrap_or(0) * 3 - 7;
        d.check(&format!("set {k}"), &Diff::call("map_set", &Diff::hjs(m), &[format!("{k}n"), format!("{v}n")]), sal_rt_map_set(d.h(m), k, v));
    }
    for k in [5, -48, i64::MIN, i64::MAX, 1000, -1000] {
        d.check(&format!("get {k}"), &Diff::call("map_get", &Diff::hjs(m), &[format!("{k}n")]), sal_rt_map_get(d.h(m), k));
        d.check(&format!("has {k}"), &Diff::call("map_has", &Diff::hjs(m), &[format!("{k}n")]), sal_rt_map_has(d.h(m), k));
    }
    let len = sal_rt_map_len(d.h(m));
    d.check("len", &Diff::call("map_len", &Diff::hjs(m), &[]), len);
    for k in [3, -48, 1000, i64::MIN, 3] {
        d.check(&format!("remove {k}"), &Diff::call("map_remove", &Diff::hjs(m), &[format!("{k}n")]), sal_rt_map_remove(d.h(m), k));
    }
    let len = sal_rt_map_len(d.h(m));
    for i in (-1..=len).chain([i64::MAX, i64::MIN]) {
        d.check(&format!("key_at {i}"), &Diff::call("map_key_at", &Diff::hjs(m), &[format!("{i}n")]), sal_rt_map_key_at(d.h(m), i));
        d.check(&format!("val_at {i}"), &Diff::call("map_val_at", &Diff::hjs(m), &[format!("{i}n")]), sal_rt_map_val_at(d.h(m), i));
    }
    let c = d.handle("clone", &Diff::call("map_clone", &Diff::hjs(m), &[]), sal_rt_map_clone(d.h(m)));
    d.check("rc shared", &Diff::call("map_rc", &Diff::hjs(m), &[]), sal_rt_map_rc(d.h(m)));
    d.check("absent remove keeps sharing", &Diff::call("map_remove", &Diff::hjs(c), &["123456n".into()]), sal_rt_map_remove(d.h(c), 123_456));
    d.check("rc still shared", &Diff::call("map_rc", &Diff::hjs(c), &[]), sal_rt_map_rc(d.h(c)));
    d.check("clone set splits", &Diff::call("map_set", &Diff::hjs(c), &["5n".into(), "500n".into()]), sal_rt_map_set(d.h(c), 5, 500));
    for (label, h) in [("orig", m), ("copy", c)] {
        d.check(&format!("{label} rc"), &Diff::call("map_rc", &Diff::hjs(h), &[]), sal_rt_map_rc(d.h(h)));
        d.check(&format!("{label} get 5"), &Diff::call("map_get", &Diff::hjs(h), &["5n".into()]), sal_rt_map_get(d.h(h), 5));
        d.check(&format!("{label} key_at 2"), &Diff::call("map_key_at", &Diff::hjs(h), &["2n".into()]), sal_rt_map_key_at(d.h(h), 2));
    }
    let c2 = d.handle("clone 2", &Diff::call("map_clone", &Diff::hjs(m), &[]), sal_rt_map_clone(d.h(m)));
    d.check("drop alias", &Diff::call("map_drop", &Diff::hjs(c2), &[]), sal_rt_map_drop(d.h(c2)));
    d.check("double drop", &Diff::call("map_drop", &Diff::hjs(c2), &[]), sal_rt_map_drop(d.h(c2)));
    d.check("stale get", &Diff::call("map_get", &Diff::hjs(c2), &["5n".into()]), sal_rt_map_get(d.h(c2), 5));
    d.check("stale set", &Diff::call("map_set", &Diff::hjs(c2), &["5n".into(), "1n".into()]), sal_rt_map_set(d.h(c2), 5, 1));
    d.check("stale key_at", &Diff::call("map_key_at", &Diff::hjs(c2), &["0n".into()]), sal_rt_map_key_at(d.h(c2), 0));
    d.check("stale len", &Diff::call("map_len", &Diff::hjs(c2), &[]), sal_rt_map_len(d.h(c2)));
    d.check("stale clone", &Diff::call("map_clone", &Diff::hjs(c2), &[]), sal_rt_map_clone(d.h(c2)));
    d.check("orig rc after alias drop", &Diff::call("map_rc", &Diff::hjs(m), &[]), sal_rt_map_rc(d.h(m)));
    d.check("null set", "e.__sal_rt_map_set(0n, 1n, 1n)", sal_rt_map_set(0, 1, 1));
    d.check("null get", "e.__sal_rt_map_get(0n, 1n)", sal_rt_map_get(0, 1));
    d.check("null val_at", "e.__sal_rt_map_val_at(0n, 0n)", sal_rt_map_val_at(0, 0));
    d.check("null len", "e.__sal_rt_map_len(0n)", sal_rt_map_len(0));
    d.check("null drop", "e.__sal_rt_map_drop(0n)", sal_rt_map_drop(0));
    d.check("null rc", "e.__sal_rt_map_rc(0n)", sal_rt_map_rc(0));
    d.check("map as set", &Diff::call("set_contains", &Diff::hjs(m), &["5n".into()]), sal_rt_set_contains(d.h(m), 5));
    let g = d.handle("grow new", "e.__sal_rt_map_new()", sal_rt_map_new());
    let mut script = String::new();
    for k in 0..300_i64 {
        let _ = write!(script, "e.__sal_rt_map_set(H[{g}], {}n, {k}n);", k * 31 - 4000);
        let _ = sal_rt_map_set(d.h(g), k * 31 - 4000, k);
    }
    d.js.push_str(&script);
    for i in [0, 150, 299, 300] {
        d.check(&format!("grown key_at {i}"), &Diff::call("map_key_at", &Diff::hjs(g), &[format!("{i}n")]), sal_rt_map_key_at(d.h(g), i));
    }
    for h in [m, c, g] {
        d.check("drop", &Diff::call("map_drop", &Diff::hjs(h), &[]), sal_rt_map_drop(d.h(h)));
    }
}

#[test]
fn map_single_word_matches_native() {
    let _guard = lock_and_reset();
    let mut d = Diff::new();
    map_ops(&mut d);
    assert_eq!(sal_rt_live_allocations(), 0);
    d.run();
}

/// Single-word set script.
fn set_ops(d: &mut Diff) {
    let s = d.handle("set new", "e.__sal_rt_set_new()", sal_rt_set_new());
    for v in [5, -3, 5, i64::MIN, 9, -3, 0, i64::MAX, 12, 13, 14] {
        d.check(&format!("insert {v}"), &Diff::call("set_insert", &Diff::hjs(s), &[format!("{v}n")]), sal_rt_set_insert(d.h(s), v));
    }
    for v in [5, 6, i64::MIN] {
        d.check(&format!("contains {v}"), &Diff::call("set_contains", &Diff::hjs(s), &[format!("{v}n")]), sal_rt_set_contains(d.h(s), v));
    }
    d.check("remove 9", &Diff::call("set_remove", &Diff::hjs(s), &["9n".into()]), sal_rt_set_remove(d.h(s), 9));
    d.check("remove absent", &Diff::call("set_remove", &Diff::hjs(s), &["9n".into()]), sal_rt_set_remove(d.h(s), 9));
    let len = sal_rt_set_len(d.h(s));
    d.check("len", &Diff::call("set_len", &Diff::hjs(s), &[]), len);
    for i in -1..=len {
        d.check(&format!("get_at {i}"), &Diff::call("set_get_at", &Diff::hjs(s), &[format!("{i}n")]), sal_rt_set_get_at(d.h(s), i));
    }
    let c = d.handle("clone", &Diff::call("set_clone", &Diff::hjs(s), &[]), sal_rt_set_clone(d.h(s)));
    d.check("present insert keeps sharing", &Diff::call("set_insert", &Diff::hjs(c), &["5n".into()]), sal_rt_set_insert(d.h(c), 5));
    d.check("rc 2", &Diff::call("set_rc", &Diff::hjs(s), &[]), sal_rt_set_rc(d.h(s)));
    d.check("insert splits", &Diff::call("set_insert", &Diff::hjs(c), &["77n".into()]), sal_rt_set_insert(d.h(c), 77));
    d.check("remove on orig splits nothing", &Diff::call("set_remove", &Diff::hjs(s), &["5n".into()]), sal_rt_set_remove(d.h(s), 5));
    for (label, h) in [("orig", s), ("copy", c)] {
        d.check(&format!("{label} rc"), &Diff::call("set_rc", &Diff::hjs(h), &[]), sal_rt_set_rc(d.h(h)));
        d.check(&format!("{label} len"), &Diff::call("set_len", &Diff::hjs(h), &[]), sal_rt_set_len(d.h(h)));
        d.check(&format!("{label} get_at 0"), &Diff::call("set_get_at", &Diff::hjs(h), &["0n".into()]), sal_rt_set_get_at(d.h(h), 0));
    }
    d.check("drop copy", &Diff::call("set_drop", &Diff::hjs(c), &[]), sal_rt_set_drop(d.h(c)));
    d.check("stale insert", &Diff::call("set_insert", &Diff::hjs(c), &["1n".into()]), sal_rt_set_insert(d.h(c), 1));
    d.check("stale get_at", &Diff::call("set_get_at", &Diff::hjs(c), &["0n".into()]), sal_rt_set_get_at(d.h(c), 0));
    d.check("null get_at", "e.__sal_rt_set_get_at(0n, 0n)", sal_rt_set_get_at(0, 0));
    d.check("null insert", "e.__sal_rt_set_insert(0n, 0n)", sal_rt_set_insert(0, 0));
    d.check("set as map", &Diff::call("map_has", &Diff::hjs(s), &["5n".into()]), sal_rt_map_has(d.h(s), 5));
    d.check("drop", &Diff::call("set_drop", &Diff::hjs(s), &[]), sal_rt_set_drop(d.h(s)));
}

#[test]
fn set_single_word_matches_native() {
    let _guard = lock_and_reset();
    let mut d = Diff::new();
    set_ops(&mut d);
    assert_eq!(sal_rt_live_allocations(), 0);
    d.run();
}

/// `sal_rt_map_set_words(m, key, val, kinds)` on both sides.
fn wset(d: &mut Diff, label: &str, m: usize, key: &[Wd], val: &[Wd], kinds: Option<&[u8]>) {
    let (kjs, k) = d.words(KEY, key);
    let (vjs, v) = d.words(VAL, val);
    let kp = kinds.map_or(null(), <[u8]>::as_ptr);
    // SAFETY: `k` / `v` / `kinds` hold the map's key / value widths of words and kind bytes.
    let native = unsafe { sal_rt_map_set_words(d.h(m), k.as_ptr(), v.as_ptr(), kp) };
    d.check(label, &Diff::call("map_set_words", &Diff::hjs(m), &[kjs, vjs, kinds_js(kinds)]), native);
}

/// A words read op into `OUT` (`n` words), checked on both sides; only the first `cmp` words
/// are compared (child-handle words are fresh aliases whose ids differ by design).
fn wread_prefix(d: &mut Diff, label: &str, js: &str, (n, cmp): (usize, usize), read: impl FnOnce(*mut i64) -> i64) {
    let mut out = vec![0_i64; n];
    let native = read(out.as_mut_ptr());
    d.check(label, js, native);
    if native == 1 {
        d.out(label, &out[..cmp]);
    }
}

/// [`wread_prefix`] comparing every word.
fn wread(d: &mut Diff, label: &str, js: &str, n: usize, read: impl FnOnce(*mut i64) -> i64) {
    wread_prefix(d, label, js, (n, n), read);
}

/// Multi-word map / set script with keyed children (R1-R8).
fn words_ops(d: &mut Diff) {
    for (label, kw, vw) in [("bad kw", 0, 1), ("bad vw", 1, 4097), ("neg", -1, 2)] {
        d.handle(label, &format!("e.__sal_rt_map_new_words({kw}n, {vw}n)"), sal_rt_map_new_words(kw, vw));
    }
    d.handle("bad set width", "e.__sal_rt_set_new_words(0n)", sal_rt_set_new_words(0));
    let m = d.handle("wmap", "e.__sal_rt_map_new_words(2n, 3n)", sal_rt_map_new_words(2, 3));
    let child = d.handle("child map", "e.__sal_rt_map_new()", sal_rt_map_new());
    let cs = d.handle("child set", "e.__sal_rt_set_new()", sal_rt_set_new());
    let inner = d.handle("inner wmap", "e.__sal_rt_map_new_words(1n, 1n)", sal_rt_map_new_words(1, 1));
    wset(d, "set a", m, &[Wd::L(1), Wd::L(0)], &[Wd::L(10), Wd::H(child), Wd::L(7)], Some(&[0, 2, 0]));
    wset(d, "set b", m, &[Wd::L(1), Wd::L(1)], &[Wd::L(20), Wd::L(0), Wd::L(0)], None);
    wset(d, "set c", m, &[Wd::L(-1), Wd::L(-1)], &[Wd::L(30), Wd::H(cs), Wd::H(inner)], Some(&[0, 3, 2]));
    d.check("child rc", &Diff::call("map_rc", &Diff::hjs(child), &[]), sal_rt_map_rc(d.h(child)));
    d.check("set child rc", &Diff::call("set_rc", &Diff::hjs(cs), &[]), sal_rt_set_rc(d.h(cs)));
    d.check("inner rc", &Diff::call("words_rc", &Diff::hjs(inner), &[]), sal_rt_words_rc(d.h(inner)));
    wset(d, "bad kind", m, &[Wd::L(2), Wd::L(2)], &[Wd::L(1), Wd::L(2), Wd::L(3)], Some(&[0, 9, 0]));
    wset(d, "dead child", m, &[Wd::L(2), Wd::L(2)], &[Wd::L(1), Wd::L(999_999), Wd::L(3)], Some(&[0, 2, 0]));
    wset(d, "kind mismatch", m, &[Wd::L(2), Wd::L(2)], &[Wd::L(1), Wd::H(child), Wd::L(3)], Some(&[0, 3, 0]));
    for (label, key) in [("get b", [1, 1]), ("get missing", [5, 5]), ("get c", [-1, -1])] {
        let (kjs, k) = d.words(KEY, &[Wd::L(key[0]), Wd::L(key[1])]);
        let js = Diff::call("map_get_words", &Diff::hjs(m), &[kjs.clone(), OUT.to_string()]);
        let h = d.h(m);
        let cmp = if key[0] < 0 { 1 } else { 3 };
        // SAFETY: two key words, three writable value words.
        wread_prefix(d, label, &js, (3, cmp), |out| unsafe { sal_rt_map_get_words(h, k.as_ptr(), out) });
        // SAFETY: two key words.
        let native = unsafe { sal_rt_map_has_words(h, k.as_ptr()) };
        d.check(&format!("has {label}"), &Diff::call("map_has_words", &Diff::hjs(m), &[kjs]), native);
    }
    for i in -1..=3 {
        let h = d.h(m);
        let js = Diff::call("map_key_at_words", &Diff::hjs(m), &[format!("{i}n"), OUT.to_string()]);
        // SAFETY: two writable key words.
        wread(d, &format!("key_at {i}"), &js, 2, |out| unsafe { sal_rt_map_key_at_words(h, i, out) });
    }
    let h = d.h(m);
    // SAFETY: three writable value words (entry 1 holds plain words only).
    wread(d, "val_at 1", &Diff::call("map_val_at_words", &Diff::hjs(m), &["1n".into(), OUT.to_string()]), 3, |out| unsafe { sal_rt_map_val_at_words(h, 1, out) });
    // SAFETY: as above.
    wread(d, "val_at 3", &Diff::call("map_val_at_words", &Diff::hjs(m), &["3n".into(), OUT.to_string()]), 3, |out| unsafe { sal_rt_map_val_at_words(h, 3, out) });
    wset(d, "overwrite a", m, &[Wd::L(1), Wd::L(0)], &[Wd::L(11), Wd::L(0), Wd::L(0)], None);
    d.check("child released", &Diff::call("map_rc", &Diff::hjs(child), &[]), sal_rt_map_rc(d.h(child)));
    let wc = d.handle("words clone", &Diff::call("words_clone", &Diff::hjs(m), &[]), sal_rt_words_clone(d.h(m)));
    d.check("words rc 2", &Diff::call("words_rc", &Diff::hjs(m), &[]), sal_rt_words_rc(d.h(m)));
    wset(d, "split write", wc, &[Wd::L(9), Wd::L(9)], &[Wd::L(1), Wd::H(child), Wd::L(0)], Some(&[0, 2, 0]));
    d.check("R7 set child", &Diff::call("set_rc", &Diff::hjs(cs), &[]), sal_rt_set_rc(d.h(cs)));
    d.check("R7 inner", &Diff::call("words_rc", &Diff::hjs(inner), &[]), sal_rt_words_rc(d.h(inner)));
    let (kjs, k) = d.words(KEY, &[Wd::L(-1), Wd::L(-1)]);
    // SAFETY: two key words.
    let native = unsafe { sal_rt_map_remove_words(d.h(wc), k.as_ptr()) };
    d.check("remove c from copy", &Diff::call("map_remove_words", &Diff::hjs(wc), std::slice::from_ref(&kjs)), native);
    // SAFETY: two key words.
    let native = unsafe { sal_rt_map_remove_words(d.h(wc), k.as_ptr()) };
    d.check("remove absent", &Diff::call("map_remove_words", &Diff::hjs(wc), &[kjs]), native);
    for (label, h) in [("orig", m), ("copy", wc)] {
        d.check(&format!("{label} words len"), &Diff::call("words_len", &Diff::hjs(h), &[]), sal_rt_words_len(d.h(h)));
        d.check(&format!("{label} set child rc"), &Diff::call("set_rc", &Diff::hjs(cs), &[]), sal_rt_set_rc(d.h(cs)));
    }
    d.check("single map is not words", &Diff::call("words_len", &Diff::hjs(child), &[]), sal_rt_words_len(d.h(child)));
    d.check("drop orig", &Diff::call("words_drop", &Diff::hjs(m), &[]), sal_rt_words_drop(d.h(m)));
    d.check("inner after orig", &Diff::call("words_rc", &Diff::hjs(inner), &[]), sal_rt_words_rc(d.h(inner)));
    d.check("drop copy", &Diff::call("words_drop", &Diff::hjs(wc), &[]), sal_rt_words_drop(d.h(wc)));
    d.check("drop copy twice", &Diff::call("words_drop", &Diff::hjs(wc), &[]), sal_rt_words_drop(d.h(wc)));
    let h = d.h(wc);
    // SAFETY: two writable words.
    wread(d, "stale key_at", &Diff::call("map_key_at_words", &Diff::hjs(wc), &["0n".into(), OUT.to_string()]), 2, |out| unsafe { sal_rt_map_key_at_words(h, 0, out) });
    d.check("child back to 1", &Diff::call("map_rc", &Diff::hjs(child), &[]), sal_rt_map_rc(d.h(child)));
    d.check("drop child", &Diff::call("map_drop", &Diff::hjs(child), &[]), sal_rt_map_drop(d.h(child)));
    d.check("drop cs", &Diff::call("set_drop", &Diff::hjs(cs), &[]), sal_rt_set_drop(d.h(cs)));
    d.check("drop inner", &Diff::call("words_drop", &Diff::hjs(inner), &[]), sal_rt_words_drop(d.h(inner)));
}

#[test]
fn words_map_matches_native_with_keyed_children() {
    let _guard = lock_and_reset();
    let mut d = Diff::new();
    words_ops(&mut d);
    assert_eq!(sal_rt_live_allocations(), 0);
    d.run();
}

/// `sal_rt_set_*_words(s, src)` on both sides.
fn wsrc(d: &mut Diff, label: &str, op: &str, s: usize, src: [i64; 3]) {
    let (js, v) = d.words(KEY, &src.map(Wd::L));
    let h = d.h(s);
    // SAFETY: three element words.
    let native = unsafe {
        match op {
            "set_insert_words" => sal_rt_set_insert_words(h, v.as_ptr()),
            "set_contains_words" => sal_rt_set_contains_words(h, v.as_ptr()),
            _ => sal_rt_set_remove_words(h, v.as_ptr()),
        }
    };
    d.check(label, &Diff::call(op, &Diff::hjs(s), &[js]), native);
}

#[test]
fn words_set_matches_native() {
    let _guard = lock_and_reset();
    let mut d = Diff::new();
    let s = d.handle("wset", "e.__sal_rt_set_new_words(3n)", sal_rt_set_new_words(3));
    for (i, src) in [[1, 2, 3], [1, 2, 3], [4, 5, 6], [-1, 0, i64::MAX], [7, 8, 9]].into_iter().enumerate() {
        wsrc(&mut d, &format!("insert {i}"), "set_insert_words", s, src);
    }
    wsrc(&mut d, "contains", "set_contains_words", s, [4, 5, 6]);
    wsrc(&mut d, "contains absent", "set_contains_words", s, [4, 5, 7]);
    let c = d.handle("clone", &Diff::call("words_clone", &Diff::hjs(s), &[]), sal_rt_words_clone(d.h(s)));
    wsrc(&mut d, "present insert keeps sharing", "set_insert_words", c, [1, 2, 3]);
    d.check("rc 2", &Diff::call("words_rc", &Diff::hjs(c), &[]), sal_rt_words_rc(d.h(c)));
    wsrc(&mut d, "remove splits", "set_remove_words", c, [4, 5, 6]);
    wsrc(&mut d, "remove absent", "set_remove_words", c, [4, 5, 6]);
    for (label, h) in [("orig", s), ("copy", c)] {
        d.check(&format!("{label} len"), &Diff::call("words_len", &Diff::hjs(h), &[]), sal_rt_words_len(d.h(h)));
        for i in [-1, 0, 1, 2, 3, 4] {
            let hv = d.h(h);
            let js = Diff::call("set_get_at_words", &Diff::hjs(h), &[format!("{i}n"), OUT.to_string()]);
            // SAFETY: three writable element words.
            wread(&mut d, &format!("{label} get_at {i}"), &js, 3, |out| unsafe { sal_rt_set_get_at_words(hv, i, out) });
        }
    }
    d.check("null contains", "e.__sal_rt_set_contains_words(0n, 1024)", 0);
    for h in [s, c] {
        d.check("drop", &Diff::call("words_drop", &Diff::hjs(h), &[]), sal_rt_words_drop(d.h(h)));
    }
    assert_eq!(sal_rt_live_allocations(), 0);
    d.run();
}

/// The keyed helpers resolve lazily: one entrypoint pulls in the engine, nothing else does.
#[test]
fn keyed_helpers_resolve_transitively() {
    let one = compile_heap_probe_module(&["__sal_rt_map_new"], 4).expect("map probe");
    let empty = compile_heap_probe_module(&[], 4).expect("empty probe");
    assert!(one.len() > empty.len());
    assert!(compile_heap_probe_module(HELPERS, 4).is_ok());
}
