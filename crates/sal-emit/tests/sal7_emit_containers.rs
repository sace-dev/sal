//! `SAL-7` (SAL 1.1.4) source emitters. C11, Rust and JS do not link the SAL heap runtime, so
//! typed containers fail closed on every element shape: a multi-word `List<Record>`,
//! `Map<UInt128, Record>`, `Queue<Choice>`, `Pool<Record>` or `Set<UInt128>` that now passes
//! `sal check` and `SAL-MIR` gets the same heap-runtime diagnostic as single-word `List<Int>`,
//! never a panic, a stale word-slot message, or source that drops container semantics.

use sal_core::{check_module_native, parse_module};
use sal_emit::{EmitTarget, emit_module};

const DECLS: &str = "record Node\n  a: UInt64\n  b: Int32\nend\nrecord Holder\n  xs: List<Int>\n  n: Int\nend\n\
choice Mode\n  Off\n  On(level: UInt128)\nend\n";

const PROGRAMS: &[(&str, &str)] = &[
    ("list_int", "  let xs: List<Int> = listNew()\n  listPush(xs, 4)\n  return listGet(xs, 0)\n"),
    ("list_record", "  let xs: List<Node> = listNew()\n  listPush(xs, Node(a: 1, b: 2))\n  return listGet(xs, 0).b as Int\n"),
    ("map_u128_record", "  let m: Map<UInt128, Node> = mapNew()\n  mapSet(m, 9, Node(a: 3, b: 4))\n  return mapGet(m, 9).b as Int\n"),
    ("queue_choice", "  let q: Queue<Mode> = queueNew()\n  queuePush(q, On(level: 5))\n  let _ = queuePop(q)\n  return queueLength(q)\n"),
    ("pool_record", "  let p: Pool<Node> = poolNew()\n  let id = poolAlloc(p, Node(a: 6, b: 7))\n  return poolGet(p, id).b as Int\n"),
    ("set_u128", "  let s: Set<UInt128> = setNew()\n  setInsert(s, 8)\n  return setLength(s)\n"),
    ("list_holder", "  let hs: List<Holder> = listNew()\n  listPush(hs, Holder(xs: listNew(), n: 1))\n  return listGet(hs, 0).n\n"),
];

#[test]
fn source_emitters_fail_closed_on_multi_word_containers_like_single_word_ones() {
    for (label, body) in PROGRAMS {
        let src = format!("{DECLS}function f() returns Int effects [alloc]\n{body}end\n");
        let module = parse_module(&src).unwrap_or_else(|e| panic!("{label}: parse: {e}"));
        check_module_native(&module).unwrap_or_else(|e| panic!("{label}: `sal check` must accept: {e:?}"));
        for target in [EmitTarget::C, EmitTarget::Rust, EmitTarget::Js] {
            let err = emit_module(&module, target).map_or_else(|e| e.to_string(), |out| format!("emitted:\n{out}"));
            assert!(err.contains("heap runtime"), "{label} / {target:?}: expected the heap-runtime denial, got: {err}");
            assert!(!err.contains("single 64-bit word"), "{label} / {target:?}: stale word-slot diagnostic: {err}");
        }
    }
}
