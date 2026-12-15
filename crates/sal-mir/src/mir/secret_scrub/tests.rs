//! Unit tests for the `Secret<T>` scrub contract (hand-built `SAL-MIR` layouts and qualifiers).

use super::{
    ScrubField, ScrubGuard, ScrubOp, ScrubOpPlan, ScrubTarget, SecretHandleKind, SecretQual, TagGuard, holds, scrub_plan,
    secret_scrub_gap, type_holds_secret,
};
use crate::mir::{MirChoice, MirError, MirField, MirModule, MirRecord, MirType, MirVariant, lower_module_to_mir};
use sal_core::numeric::IntWidth;
use sal_core::parse_module;
use std::collections::BTreeSet;

const U8: MirType = MirType::Int(IntWidth::UInt8);
const U64: MirType = MirType::Int(IntWidth::UInt64);
const I64: MirType = MirType::Int(IntWidth::Int64);
const KEY: ScrubTarget = ScrubTarget::StackBytes { bytes: 8, align: 8 };
const STR: ScrubTarget = ScrubTarget::HandleBuffer { kind: SecretHandleKind::String };
const PLAIN: SecretQual = SecretQual::Plain;

/// `Secret<T>` over a plain `T`.
fn sec() -> SecretQual {
    SecretQual::Secret(Box::new(SecretQual::Plain))
}

/// Element / payload qualifiers `q`.
fn elem(q: SecretQual) -> SecretQual {
    SecretQual::from_args(vec![q])
}

fn rec(name: &str) -> MirType {
    MirType::Record(name.to_string())
}

fn at(offset: u32, guards: Vec<TagGuard>, target: ScrubTarget) -> ScrubField {
    ScrubField { offset, guards, target }
}

fn sealed(tag_offset: u32) -> Vec<TagGuard> {
    vec![TagGuard { tag_offset, tag_bytes: 1, tag: 1 }]
}

// @sace-calls sec
/// `Cred { key: Secret<UInt64>, tag: Int }`, `Outer { seq, cred: Cred }`, `Envelope { seq, pkt }`,
/// `Plain { a }`, `Node { k: Secret<Int>, next: Own<Node> }`, `Packet = Open(v) | Sealed(s)`.
fn module() -> MirModule {
    let f = |name: &str, ty: MirType, offset: u32| MirField { name: name.to_string(), ty, offset };
    let mut mir = MirModule::default();
    let mut add = |name: &str, fields: Vec<MirField>, size: u32| {
        mir.records.insert(name.to_string(), MirRecord { name: name.to_string(), fields, size, align: 8 });
    };
    add("Cred", vec![f("key", U64, 0), f("tag", I64, 8)], 16);
    add("Outer", vec![f("seq", I64, 0), f("cred", rec("Cred"), 8)], 24);
    add("Envelope", vec![f("seq", I64, 0), f("pkt", MirType::Choice("Packet".to_string()), 8)], 24);
    add("Plain", vec![f("a", I64, 0)], 8);
    add("Node", vec![f("k", I64, 0), f("next", MirType::Own(Box::new(rec("Node"))), 8)], 16);
    let variant = |name: &str, tag: i64, fields: Vec<MirField>| MirVariant { name: name.to_string(), tag, fields };
    let variants = vec![variant("Open", 0, vec![f("v", I64, 8)]), variant("Sealed", 1, vec![f("s", MirType::String, 8)])];
    let packet = MirChoice { name: "Packet".to_string(), variants, size: 16, align: 8, tag_bytes: 1, origin: crate::mir::MirChoiceOrigin::User };
    mir.choices.insert("Packet".to_string(), packet);
    for (name, rows) in [("Cred", vec![vec![sec(), PLAIN]]), ("Node", vec![vec![sec(), PLAIN]]), ("Packet", vec![vec![PLAIN], vec![sec()]])] {
        mir.scrubs.fields.insert(name.to_string(), rows);
    }
    mir
}

// @sace-calls module
// @sace-calls sec
// @sace-calls elem
// @sace-calls scrub_plan
// @sace-calls secret_scrub_gap
#[test]
fn secret_scalars_handles_and_byte_arrays_plan_directly() {
    let mir = module();
    let bytes = ScrubTarget::HandleBuffer { kind: SecretHandleKind::Bytes };
    let array = MirType::Array(Box::new(U8), 32);
    let cases = [(U64, sec(), KEY), (MirType::String, sec(), STR), (MirType::Bytes, sec(), bytes)];
    let byte_arrays = [sec(), elem(sec())].map(|q| (array.clone(), q, ScrubTarget::StackBytes { bytes: 32, align: 1 }));
    for (ty, qual, want) in cases.into_iter().chain(byte_arrays) {
        assert_eq!(scrub_plan(&mir, &ty, &qual), Some(want), "{ty:?} {qual:?}");
        assert_eq!(secret_scrub_gap(&mir, &ty, &qual), None);
        assert_eq!(scrub_plan(&mir, &ty, &PLAIN), None, "the representation alone is never secret");
    }
    assert_eq!(scrub_plan(&mir, &rec("Plain"), &sec()), Some(KEY), "a fully secret record is one byte range");
}

// @sace-calls module
// @sace-calls rec
// @sace-calls at
// @sace-calls sealed
// @sace-calls sec
// @sace-calls scrub_plan
#[test]
fn records_choices_and_arrays_scrub_only_their_secret_fields() {
    let mir = module();
    let plan = |ty: MirType| scrub_plan(&mir, &ty, &PLAIN);
    let fields = |v: Vec<ScrubField>| Some(ScrubTarget::AggregateFields(v));
    assert_eq!(plan(rec("Cred")), fields(vec![at(0, vec![], KEY)]));
    assert_eq!(plan(rec("Outer")), fields(vec![at(8, vec![], KEY)]));
    assert_eq!(plan(MirType::Array(Box::new(rec("Cred")), 2)), fields(vec![at(0, vec![], KEY), at(16, vec![], KEY)]));
    let packet = MirType::Choice("Packet".to_string());
    assert_eq!(plan(packet.clone()), fields(vec![at(8, sealed(0), STR)]));
    assert_eq!(plan(rec("Envelope")), fields(vec![at(16, sealed(8), STR)]), "nested guards use absolute tag offsets");
    let whole = ScrubTarget::StackBytes { bytes: 16, align: 8 };
    assert_eq!(scrub_plan(&mir, &packet, &sec()), fields(vec![at(8, sealed(0), STR), at(0, vec![], whole)]), "handles first");
    let pair = MirType::Array(Box::new(packet), 2);
    assert_eq!(plan(pair), fields(vec![at(8, sealed(0), STR), at(24, sealed(16), STR)]));
    assert!(type_holds_secret(&mir, &rec("Outer")) && !type_holds_secret(&mir, &rec("Plain")));
}

// @sace-calls module
// @sace-calls rec
// @sace-calls sec
// @sace-calls elem
// @sace-calls scrub_plan
// @sace-calls holds
// @sace-calls secret_scrub_gap
#[test]
fn non_secret_types_views_boxes_and_gaps() {
    let mir = module();
    let plain = [I64, MirType::String, MirType::Bytes, rec("Plain"), MirType::Array(Box::new(I64), 4)];
    let list = MirType::Container("List".to_string(), vec![I64]);
    for ty in plain.into_iter().chain([MirType::Own(Box::new(rec("Plain"))), list.clone()]) {
        assert_eq!((scrub_plan(&mir, &ty, &PLAIN), type_holds_secret(&mir, &ty), secret_scrub_gap(&mir, &ty, &PLAIN)), (None, false, None));
    }
    let view = MirType::Slice(Box::new(I64));
    assert_eq!(scrub_plan(&mir, &view, &elem(sec())), None, "borrowed views never scrub");
    assert!(holds(&mir, &view, &elem(sec()), &mut BTreeSet::new()));
    let boxed = |payload: ScrubTarget| Some(ScrubTarget::OwnBox { payload: Box::new(payload) });
    let cred_box = boxed(ScrubTarget::AggregateFields(vec![at(0, vec![], KEY)]));
    assert_eq!(scrub_plan(&mir, &MirType::Own(Box::new(rec("Cred"))), &PLAIN), cred_box);
    assert_eq!(scrub_plan(&mir, &MirType::Own(Box::new(I64)), &sec()), boxed(KEY));
    for (gap, qual) in [(list, elem(sec())), (MirType::Decimal, sec()), (rec("Node"), PLAIN)] {
        assert_eq!(scrub_plan(&mir, &gap, &qual), None, "{gap:?}");
        assert!(secret_scrub_gap(&mir, &gap, &qual).is_some(), "{gap:?} must fail closed");
    }
}

// @sace-calls module
// @sace-calls rec
// @sace-calls sec
// @sace-calls scrub_plan
/// [`ScrubOpPlan::new`] orders runtime scrubs (box payloads first, under a liveness guard), the
/// `Own` release, then the zeroing of every byte range and handle slot.
#[test]
fn op_plans_run_runtime_scrubs_then_the_release_then_zeroing() -> Result<(), String> {
    let mir = module();
    let ops = |ty: MirType, qual: SecretQual, own: bool| scrub_plan(&mir, &ty, &qual).map(|t| ScrubOpPlan::new(&t, own).ops).ok_or("no plan");
    let tag = |at: Vec<u32>| ScrubGuard::Tag { at, bytes: 1, tag: 1 };
    let str_scrub = |at: Vec<u32>, guards| ScrubOp::RuntimeScrub { symbol: "sal_rt_secret_scrub_str", at, guards };
    let zero = |offset, bytes| ScrubOp::VolatileZero { offset, bytes, align: 8 };
    assert_eq!(ops(rec("Envelope"), PLAIN, false)?, [str_scrub(vec![16], vec![tag(vec![8])]), zero(16, 8)]);
    assert_eq!(ops(MirType::Choice("Packet".to_string()), sec(), false)?, [str_scrub(vec![8], vec![tag(vec![0])]), zero(8, 8), zero(0, 16)]);
    let boxed = ops(MirType::Own(Box::new(MirType::Choice("Packet".to_string()))), PLAIN, true)?;
    let own_scrub = ScrubOp::RuntimeScrub { symbol: "sal_rt_own_scrub", at: vec![0], guards: Vec::new() };
    assert_eq!(boxed, [str_scrub(vec![0, 8], vec![ScrubGuard::Live(vec![0]), tag(vec![0, 0])]), own_scrub, ScrubOp::OwnDrop]);
    let plan = ScrubOpPlan { ops: boxed };
    assert!(plan.calls_runtime() && !plan.zeroes_storage());
    Ok(())
}

// @sace-calls lower_module_to_mir
// @sace-calls from_args
// @sace-calls place_qual
/// Neon P2-2: a self-referential `unit` alias (through an array, a box, or an alias chain)
/// in an unchecked AST fails with a clean `MirError` instead of overflowing the stack.
#[test]
fn recursive_unit_aliases_fail_cleanly() -> Result<(), String> {
    for units in ["unit A: Array<A, 2>\n", "unit A: Own<A>\n", "unit A: Array<B, 2>\nunit B: Secret<A>\n"] {
        let module = parse_module(&format!("{units}function f() returns Int do return 0 end\n")).map_err(|e| e.to_string())?;
        assert!(matches!(lower_module_to_mir(&module, None), Err(MirError::Lower { .. })), "{units}");
    }
    // Only `unit` expansions count toward the cap: 40 unit-free `Secret<Array<..>>` layers
    // resolve to plain arrays, the wrappers recorded as qualifiers.
    let deep = (0..40).fold("Int".to_string(), |t, _| format!("Secret<Array<{t}, 1>>"));
    let module = parse_module(&format!("function f(a: {deep}) returns Int do return 0 end\n")).map_err(|e| e.to_string())?;
    let mir = lower_module_to_mir(&module, None).map_err(|e| e.to_string())?;
    let want = (0..40).fold(I64, |t, _| MirType::Array(Box::new(t), 1));
    assert_eq!(mir.functions.first().and_then(|f| f.params.first()).map(|p| &p.ty), Some(&want));
    let qual = (0..40).fold(PLAIN, |q, _| SecretQual::Secret(Box::new(elem(q))));
    assert_eq!(mir.scrubs.place_qual("f", "a", &[]), &qual);
    Ok(())
}
