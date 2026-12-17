//! Wave 4D certified pure loop fusion (`sal_mir::fuse`): a 2-stage (and 3-stage) pure
//! array pipeline whose every site is certified fuses into one loop with no intermediate array,
//! and its certified nodes are re-keyed onto the rewritten body. Escaping arrays, `arr[i + 1]`,
//! `break`, differing bounds, consumer writes, cross-loop locals, effectful functions, and
//! unproved or partly proved loops are never fused.

mod common;

use common::check_sal;
use sal_core::TargetId;
use sal_mir::debug_map::for_each_stmt;
use sal_mir::elide::{PlainLowering, ProofLink, elide_proved_for_target, link_proved};
use sal_mir::facts::{FactTrust, FnFacts, ProvedFacts, fir_fn_hash};
use sal_mir::fir::{SiteKind, lower_spec_to_fir_partial};
use sal_mir::mir::{MirExprKind, MirFunction, MirModule, MirStmt, obligation_site_nodes, verify_mir};
use sal_mir::fuse::{fuse_linked, fuse_proved_loops};
use sal_mir::spec::lower_module_to_spec_mir;
use sal_mir::lower_module_to_mir;
use std::collections::BTreeSet;

/// Every site is safe on every input (`& 255` / `& 15` keep the products tiny).
const PIPE: &str = "function pipe(n: Int, k: Int) returns Int
  effects none
do
  var tmp: Array<Int, 8> = [0; 8]
  for i in 0..8
    arraySet(edit tmp, i, (i & 7) * 3 + (n & 255))
  end
  var acc = 0
  for i in 0..8
    acc = acc + arrayGet(tmp, i) * (k & 15)
  end
  return acc
end
";

/// Three stages: `tmp` feeds `sq`, which feeds the sum.
const THREE: &str = "function three(n: Int) returns Int
  effects none
do
  var tmp: Array<Int, 16> = [0; 16]
  var sq: Array<Int, 16> = [0; 16]
  for i in 0..16
    arraySet(edit tmp, i, (n & 1023) + i)
  end
  for i in 0..16
    arraySet(edit sq, i, arrayGet(tmp, i) * 2)
  end
  var acc = 0
  for i in 0..16
    acc = acc + arrayGet(sq, i)
  end
  return acc
end
";

/// Certified facts for every site `keep` admits, for every function `FIR` lowers.
fn fuse_facts(src: &str, keep: &dyn Fn(&str, SiteKind) -> bool) -> ProvedFacts {
    let module = check_sal(src);
    let (fir, _) = lower_spec_to_fir_partial(&lower_module_to_spec_mir(&module, None).expect("spec MIR"));
    let mut out = ProvedFacts::default();
    for f in &fir.functions {
        let sites = f.sites.iter().filter(|s| keep(&f.name, s.kind)).map(|s| (s.id, FactTrust::Certified)).collect();
        out.functions.insert(f.name.clone(), FnFacts { fir_hash: fir_fn_hash(&fir, f), elide_sites: sites });
    }
    out
}

/// `src` lowered and linked against `facts` exactly like a backend does before fusion.
fn fuse_linked_mir(src: &str, facts: &ProvedFacts) -> (MirModule, ProofLink) {
    let module = check_sal(src);
    let el = elide_proved_for_target(&module, TargetId::Native, facts, None, false);
    let mut mir = lower_module_to_mir(&el.module, None).expect("MIR");
    let link = link_proved(&mut mir, &el, None, &mut PlainLowering).expect("link");
    (mir, link)
}

fn all_sites(src: &str) -> ProvedFacts {
    fuse_facts(src, &|_, _| true)
}

fn func<'m>(mir: &'m MirModule, name: &str) -> &'m MirFunction {
    mir.functions.iter().find(|f| f.name == name).expect("function")
}

/// `(for loops, arraySets, arrayGets, Let names)` anywhere in `f`.
fn shape(f: &MirFunction) -> (usize, usize, usize, BTreeSet<String>) {
    fn gets(e: &sal_mir::mir::MirExpr) -> usize {
        let own = usize::from(matches!(e.kind, MirExprKind::ArrayGet { .. }));
        own + match &e.kind {
            MirExprKind::Binary { lhs, rhs, .. } => gets(lhs) + gets(rhs),
            MirExprKind::ArrayGet { array, index } => gets(array) + gets(index),
            _ => 0,
        }
    }
    let (mut loops, mut sets, mut get_n, mut lets) = (0, 0, 0, BTreeSet::new());
    for_each_stmt(&f.body, &mut |_, s| match s {
        MirStmt::ForRange { .. } => loops += 1,
        MirStmt::ArraySet { .. } => sets += 1,
        MirStmt::Let { name, value, .. } => {
            lets.insert(name.clone());
            get_n += gets(value);
        }
        MirStmt::Assign { value, .. } | MirStmt::Return(Some(value)) => get_n += gets(value),
        _ => {}
    });
    (loops, sets, get_n, lets)
}

/// `(for loops, arraySets, arrayGets)` of `f`.
fn counts(f: &MirFunction) -> (usize, usize, usize) {
    let (loops, sets, gets, _) = shape(f);
    (loops, sets, gets)
}

/// Every certified key names a live site of `mir`, and every site of `f` is still certified.
fn assert_rekeyed(mir: &MirModule, link: &ProofLink, f: &str) {
    let live: BTreeSet<_> = mir.functions.iter().flat_map(|g| obligation_site_nodes(g, &|_| 1)).map(|(s, n)| (n, s.kind)).collect();
    assert!(link.nodes.keys().all(|k| live.contains(k)), "stale certified node after fusion");
    let sites = obligation_site_nodes(func(mir, f), &|_| 0);
    assert!(!sites.is_empty() && sites.iter().all(|(s, n)| link.nodes.contains_key(&(*n, s.kind))), "{f}: lost a certificate");
}

#[test]
fn certified_two_stage_pipeline_fuses_into_one_loop_without_the_array() {
    let (mut mir, mut link) = fuse_linked_mir(PIPE, &all_sites(PIPE));
    let before = link.nodes.len();
    assert_eq!(shape(func(&mir, "pipe")).0, 2);
    let report = fuse_proved_loops(&mut mir, &mut link);
    assert_eq!(report.fused, vec!["pipe: fused `tmp`".to_owned()]);
    let (loops, sets, gets, lets) = shape(func(&mir, "pipe"));
    assert_eq!((loops, sets, gets), (1, 0, 0), "{:#?}", func(&mir, "pipe").body);
    assert!(!lets.contains("tmp") && lets.iter().any(|l| l.starts_with("fuse.")), "{lets:?}");
    // Exactly the producer `arraySet` and the consumer `arrayGet` bounds checks are gone.
    assert_eq!(link.nodes.len(), before - 2);
    assert!(!link.nodes.keys().any(|(_, k)| *k == SiteKind::ArrayBounds));
    assert_rekeyed(&mir, &link, "pipe");
    assert!(link.is_total("pipe"));
    verify_mir(&mir).expect("fused MIR verifies");
}

#[test]
fn three_stage_pipeline_fuses_fully_and_nested_blocks_fuse_too() {
    let (mut mir, mut link) = fuse_linked_mir(THREE, &all_sites(THREE));
    let report = fuse_proved_loops(&mut mir, &mut link);
    assert_eq!(report.fused, vec!["three: fused `tmp`".to_owned(), "three: fused `sq`".to_owned()]);
    assert_eq!(counts(func(&mir, "three")), (1, 0, 0));
    assert_rekeyed(&mir, &link, "three");
    verify_mir(&mir).expect("fused MIR verifies");
    // The same pipeline inside an `if` body.
    let nested = PIPE.replace("do\n  var tmp", "do\n  if n > 0\n  var tmp").replace("  return acc\nend", "  return acc\n  end\n  return 0\nend");
    let (mut mir, mut link) = fuse_linked_mir(&nested, &all_sites(&nested));
    assert_eq!(fuse_proved_loops(&mut mir, &mut link).fused.len(), 1, "{nested}");
    assert_eq!(counts(func(&mir, "pipe")), (1, 0, 0));
    assert_rekeyed(&mir, &link, "pipe");
}

/// Variants of [`PIPE`] that must never fuse, with why.
fn blocked_variants() -> Vec<(&'static str, String)> {
    let escape_call = format!("function first(a: Array<Int, 8>) returns Int\n  effects none\ndo\n  return arrayGet(a, 0)\nend\n{}", PIPE.replace("return acc\n", "return acc + first(tmp)\n"));
    vec![
        ("read after the consumer", PIPE.replace("return acc\n", "return acc + arrayGet(tmp, 3)\n")),
        ("escapes into a call", escape_call),
        ("arr[i + 1]", PIPE.replace("0..8", "0..7").replace("arrayGet(tmp, i)", "arrayGet(tmp, i + 1)")),
        ("break in the producer", PIPE.replace("    arraySet(edit tmp", "    if i == 5\n      break\n    end\n    arraySet(edit tmp")),
        ("break in the consumer", PIPE.replace("    acc = acc +", "    if i == 6\n      break\n    end\n    acc = acc +")),
        ("differing bounds", PIPE.replacen("0..8", "0..7", 1)),
        ("consumer writes the array", PIPE.replace("    acc = acc + arrayGet(tmp, i) * (k & 15)\n", "    acc = acc + arrayGet(tmp, i) * (k & 15)\n    arraySet(edit tmp, i, 0)\n")),
        ("cross-loop local", PIPE.replace("  var tmp", "  var last = 0\n  var tmp").replace("(n & 255))\n", "(n & 255))\n    last = i\n").replace("* (k & 15)", "* (k & 15) + last")),
        ("effectful", PIPE.replace("  effects none\n", "  effects [io]\n")),
    ]
}

#[test]
fn escaping_shifted_breaking_misaligned_and_interfering_loops_never_fuse() {
    for (why, src) in blocked_variants() {
        let (mut mir, mut link) = fuse_linked_mir(&src, &all_sites(&src));
        let (body, nodes) = (func(&mir, "pipe").body.clone(), link.nodes.clone());
        let report = fuse_proved_loops(&mut mir, &mut link);
        assert!(report.fused.is_empty(), "{why}: {report:?}\n{src}");
        assert_eq!(func(&mir, "pipe").body, body, "{why}: body changed");
        assert_eq!(link.nodes, nodes, "{why}: certificates changed");
    }
}

#[test]
fn unproved_or_partly_proved_loops_never_fuse() {
    let skip_pipe = fuse_facts(PIPE, &|f, _| f != "pipe");
    let no_add = fuse_facts(PIPE, &|_, k| k != SiteKind::AddOverflow);
    let no_bounds = fuse_facts(PIPE, &|_, k| k != SiteKind::ArrayBounds);
    for (why, facts) in [("unproved", skip_pipe), ("consumer add unproved", no_add), ("bounds unproved", no_bounds)] {
        let (mut mir, mut link) = fuse_linked_mir(PIPE, &facts);
        let body = func(&mir, "pipe").body.clone();
        assert!(fuse_proved_loops(&mut mir, &mut link).fused.is_empty(), "{why}");
        assert_eq!(func(&mir, "pipe").body, body, "{why}");
        assert_eq!(shape(func(&mir, "pipe")).0, 2, "{why}");
    }
    // Disabled (`-g`, dev builds) the hook is a no-op even on a fully certified pipeline.
    let (mut mir, link) = fuse_linked_mir(PIPE, &all_sites(PIPE));
    let nodes = link.nodes.clone();
    let link = fuse_linked(link, &mut mir, false);
    assert_eq!((shape(func(&mir, "pipe")).0, link.nodes), (2, nodes));
}
