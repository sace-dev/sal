//! Plan shapes of [`super::words`] and [`super::ffi`] over a small lowered module.

use super::{
    ChildKindPlan, FfiArgStep, FfiCallPlan, FfiCheck, FfiRetStep, KindStep, KindWalk, PackPlan, PackStep, ReadPlan, StagePlan, Unpack, WordsArg,
    WordsNew, WordsOpPlan, WordsRet, ffi_call_plan, ffi_value_checks, words_op_plan,
};
use crate::mir::ffi_abi::FfiStatus;
use crate::mir::{MirChoice, MirExtern, MirField, MirModule, MirParam, MirType, MirVariant, lower_module_to_mir};
use sal_core::ast::ParamMode;
use sal_core::numeric::IntWidth::{Int32, Int64, Int128};
use sal_core::parse_module;
use std::slice::from_ref;

const SRC: &str = "record Pt\n  x: Int\n  y: Int32\nend\nrecord Flags\n  a: Bool\n  b: Bool\nend\n\
    record Holder\n  xs: List<Int>\n  n: Int\nend\n\
    choice Shape\n  Dot\n  Circle(r: Int)\n  Pair(a: Int128, b: Int)\nend\n\
    choice Bag\n  NoItems\n  Items(xs: List<Int>)\nend\nfunction f() returns Int do return 0 end\n";

const I64: MirType = MirType::Int(Int64);

// @sace-calls lower_module_to_mir
fn module() -> Result<MirModule, String> {
    lower_module_to_mir(&parse_module(SRC).map_err(|e| e.to_string())?, None).map_err(|e| e.to_string())
}

fn named(n: &str) -> MirType {
    if matches!(n, "Shape" | "Bag") { MirType::Choice(n.to_string()) } else { MirType::Record(n.to_string()) }
}

fn cont(family: &str, args: &[MirType]) -> MirType {
    MirType::Container(family.to_string(), args.to_vec())
}

// @sace-calls words_op_plan
fn plan(mir: &MirModule, symbol: &str, args: &[&MirType], ret: &MirType) -> Result<WordsOpPlan, String> {
    words_op_plan(mir, symbol, args, ret).ok_or_else(|| format!("`{symbol}` must have a words plan"))
}

fn stage(words: u32, pack: Option<PackPlan>, kinds: ChildKindPlan, pass_kinds: bool) -> WordsArg {
    WordsArg::Stage { plan: StagePlan::Inline { words, pack, kinds }, pass_kinds }
}

fn variant<'a>(mir: &'a MirModule, choice: &str, name: &str) -> Result<&'a MirVariant, String> {
    let c = mir.choices.get(choice).ok_or("choice")?;
    c.variants.iter().find(|v| v.name.rsplit([':', '_']).next() == Some(name)).ok_or_else(|| format!("{choice}.{name}"))
}

// @sace-calls plan
// @sace-calls lead
/// Single-word slots keep the old entrypoints; constructors pass slot words (and the pool cap).
#[test]
fn single_word_ops_have_no_plan_and_constructors_pass_words() -> Result<(), String> {
    let mir = module()?;
    let ints = cont("List", &[I64]);
    assert_eq!(words_op_plan(&mir, "sal_rt_list_push", &[&ints, &I64], &I64), None);
    assert_eq!(words_op_plan(&mir, "sal_rt_str_eq", &[&I64, &I64], &MirType::Bool), None);
    let pts = cont("List", &[named("Pt")]);
    let new = plan(&mir, "sal_rt_list_new", &[], &pts)?;
    assert_eq!(new, WordsOpPlan { target: "sal_rt_list_new_words".into(), new: Some(WordsNew { key_words: None, words: 2, cap: None }), args: vec![], ret: WordsRet::Word });
    let map = cont("Map", &[I64, named("Pt")]);
    let new = plan(&mir, "sal_rt_map_new", &[], &map)?.new.ok_or("map new")?;
    assert_eq!(new.lead(), [1, 2]);
    let pool = plan(&mir, "sal_rt_pool_new", &[], &cont("Pool", &[named("Holder")]))?;
    assert_eq!((pool.target.as_str(), pool.new.map(|n| n.lead())), ("sal_rt_pool_new_words", Some(vec![2, -1])));
    let drop = plan(&mir, "sal_rt_list_drop", &[&pts], &MirType::Unit)?;
    assert_eq!((drop.target.as_str(), drop.new, drop.args, drop.ret), ("sal_rt_words_drop", None, vec![WordsArg::Word], WordsRet::Word));
    Ok(())
}

// @sace-calls plan
// @sace-calls stage
/// Writes stage padded records field by field, dense records by one copy, `Bool` per field.
#[test]
fn writes_pack_fields_memcpy_and_static_kinds() -> Result<(), String> {
    let mir = module()?;
    let pt = named("Pt");
    let push = plan(&mir, "sal_rt_list_push", &[&cont("List", from_ref(&pt)), &pt], &I64)?;
    let fields = PackPlan::Fields(vec![PackStep { offset: 0, plan: PackPlan::Scalar(I64) }, PackStep { offset: 8, plan: PackPlan::Scalar(MirType::Int(Int32)) }]);
    assert_eq!((push.target.as_str(), &push.args, &push.ret), ("sal_rt_list_push_words", &vec![WordsArg::Word, stage(2, Some(fields), ChildKindPlan::None, true)], &WordsRet::Word));
    let flags = named("Flags");
    let ins = plan(&mir, "sal_rt_set_insert", &[&cont("Set", from_ref(&flags)), &flags], &I64)?;
    let bools = PackPlan::Fields(vec![PackStep { offset: 0, plan: PackPlan::Scalar(MirType::Bool) }, PackStep { offset: 1, plan: PackPlan::Scalar(MirType::Bool) }]);
    assert_eq!(ins.args.get(1), Some(&stage(1, Some(bools), ChildKindPlan::None, false)));
    let holder = named("Holder");
    let set = plan(&mir, "sal_rt_list_set", &[&cont("List", from_ref(&holder)), &I64, &holder], &MirType::Bool)?;
    let memcpy = PackPlan::Memcpy { bytes: 16, align: 8 };
    assert_eq!(set.args, vec![WordsArg::Word, WordsArg::Word, stage(2, Some(memcpy), ChildKindPlan::Static(vec![1, 0]), true)]);
    let arr = MirType::Array(Box::new(holder), 2);
    let push = plan(&mir, "sal_rt_queue_push", &[&cont("Queue", from_ref(&arr)), &arr], &I64)?;
    assert_eq!(push.args.get(1), Some(&stage(4, Some(PackPlan::Memcpy { bytes: 32, align: 8 }), ChildKindPlan::Static(vec![1, 0, 1, 0]), true)));
    let wide = MirType::Int(Int128);
    let push = plan(&mir, "sal_rt_list_push", &[&cont("List", from_ref(&wide)), &wide], &I64)?;
    assert_eq!(push.args.get(1), Some(&stage(2, None, ChildKindPlan::None, true)));
    Ok(())
}

// @sace-calls plan
// @sace-calls stage
// @sace-calls variant
/// Choices pack their tag plus the active variant; handle-holding variants need a runtime walk.
#[test]
fn choices_pack_active_variants_and_walk_kinds() -> Result<(), String> {
    let mir = module()?;
    let (shape, bag) = (named("Shape"), named("Bag"));
    let repr = |n: &str| mir.choices.get(n).map(MirChoice::tag_repr).ok_or("choice");
    let field = |v: &MirVariant, i: usize| v.fields.get(i).map(|f: &MirField| f.offset).ok_or("field");
    let (circle, pair, items) = (variant(&mir, "Shape", "Circle")?, variant(&mir, "Shape", "Pair")?, variant(&mir, "Bag", "Items")?);
    let push = plan(&mir, "sal_rt_list_push", &[&cont("List", from_ref(&shape)), &shape], &I64)?;
    let want = PackPlan::Choice {
        ty: shape.clone(),
        tag: repr("Shape")?,
        variants: vec![
            (circle.tag, vec![PackStep { offset: field(circle, 0)?, plan: PackPlan::Scalar(I64) }]),
            (pair.tag, vec![PackStep { offset: field(pair, 0)?, plan: PackPlan::Scalar(MirType::Int(Int128)) }, PackStep { offset: field(pair, 1)?, plan: PackPlan::Scalar(I64) }]),
        ],
    };
    assert_eq!(push.args.get(1), Some(&stage(6, Some(want), ChildKindPlan::None, true)));
    let list = cont("List", &[I64]);
    let pack = PackPlan::Choice { ty: bag.clone(), tag: repr("Bag")?, variants: vec![(items.tag, vec![PackStep { offset: field(items, 0)?, plan: PackPlan::Scalar(list) }])] };
    let walk = KindWalk::Choice { ty: bag.clone(), variants: vec![(items.tag, vec![KindStep { offset: field(items, 0)?, walk: KindWalk::Leaf(1) }])] };
    let push = plan(&mir, "sal_rt_list_push", &[&cont("List", from_ref(&bag)), &bag], &I64)?;
    assert_eq!(push.args.get(1), Some(&stage(2, Some(pack.clone()), ChildKindPlan::Walk(walk.clone()), true)));
    let arr = MirType::Array(Box::new(bag), 3);
    let push = plan(&mir, "sal_rt_list_push", &[&cont("List", from_ref(&arr)), &arr], &I64)?;
    let pack = PackPlan::Array { len: 3, stride: 16, elem: Box::new(pack) };
    let walk = KindWalk::Array { len: 3, stride: 16, elem: Box::new(walk) };
    assert_eq!(push.args.get(1), Some(&stage(6, Some(pack), ChildKindPlan::Walk(walk), true)));
    Ok(())
}

// @sace-calls plan
// @sace-calls stage
/// Reads unpack in place (whole 8-aligned words), by copy, as a scalar, or as one word; map
/// keys stage without kinds and `Word64` halves of a map stage one word.
#[test]
fn reads_and_map_keys_pick_the_exact_unpacking() -> Result<(), String> {
    let mir = module()?;
    let (pt, flags, wide) = (named("Pt"), named("Flags"), MirType::Int(Int128));
    let read = |symbol: &str, c: &MirType, ret: &MirType| -> Result<WordsRet, String> { Ok(plan(&mir, symbol, &[c, &I64], ret)?.ret) };
    let rp = |words, byte_size, byte_align, unpack| WordsRet::Read(ReadPlan { words, byte_size, byte_align, unpack });
    assert_eq!(read("sal_rt_list_get", &cont("List", from_ref(&pt)), &pt)?, rp(2, 16, 8, Unpack::Aggregate { in_place: true }));
    assert_eq!(read("sal_rt_set_get_at", &cont("Set", from_ref(&flags)), &flags)?, rp(1, 2, 1, Unpack::Aggregate { in_place: false }));
    assert_eq!(read("sal_rt_list_get", &cont("List", from_ref(&wide)), &wide)?, rp(2, 16, 16, Unpack::Scalar));
    let pop = plan(&mir, "sal_rt_queue_pop", &[&cont("Queue", from_ref(&pt))], &pt)?;
    assert_eq!(pop.ret, rp(2, 16, 8, Unpack::Aggregate { in_place: true }));
    let by_pt = cont("Map", &[pt.clone(), I64]);
    let fields = PackPlan::Fields(vec![PackStep { offset: 0, plan: PackPlan::Scalar(I64) }, PackStep { offset: 8, plan: PackPlan::Scalar(MirType::Int(Int32)) }]);
    let get = plan(&mir, "sal_rt_map_get", &[&by_pt, &pt], &I64)?;
    assert_eq!((get.args, get.ret), (vec![WordsArg::Word, stage(2, Some(fields), ChildKindPlan::None, false)], rp(1, 8, 8, Unpack::Word)));
    let to_pt = cont("Map", &[I64, pt.clone()]);
    let set = plan(&mir, "sal_rt_map_set", &[&to_pt, &I64, &pt], &I64)?;
    assert_eq!(set.args.get(1), Some(&WordsArg::Stage { plan: StagePlan::Word, pass_kinds: false }));
    assert_eq!(read("sal_rt_map_key_at", &by_pt, &pt)?, rp(2, 16, 8, Unpack::Aggregate { in_place: true }));
    Ok(())
}

fn param(ty: MirType, mode: ParamMode) -> MirParam {
    MirParam { name: "p".into(), ty, mode }
}

fn ext(params: Vec<MirParam>, ret: MirType) -> MirExtern {
    MirExtern { name: "ffi::f".into(), params, ret }
}

/// `Option` / `Result` choices shaped like `mono`'s synthesized ones.
fn status_module() -> MirModule {
    let f = |name: &str, ty: MirType, offset| MirField { name: name.into(), ty, offset };
    let v = |name: &str, tag, fields| MirVariant { name: name.into(), tag, fields };
    let c = |name: &str, variants| {
        let origin = if name.starts_with("__sal_opt_") { crate::mir::MirChoiceOrigin::Option } else { crate::mir::MirChoiceOrigin::Result };
        MirChoice { name: name.into(), variants, size: 16, align: 8, tag_bytes: 1, origin }
    };
    let mut m = MirModule::default();
    m.choices.insert("__sal_opt_Int".into(), c("__sal_opt_Int", vec![v("Some", 0, vec![f("value", I64, 8)]), v("None", 1, vec![])]));
    m.choices.insert("__sal_res_Int_Int32".into(), c("__sal_res_Int_Int32", vec![v("Ok", 0, vec![f("value", I64, 8)]), v("Err", 1, vec![f("error", MirType::Int(Int32), 8)])]));
    m
}

// @sace-calls ffi_call_plan
// @sace-calls is_ptr_len
// @sace-calls param
// @sace-calls ext
/// Every parameter step, in C order, with a `void` result.
#[test]
fn ffi_params_marshal_scalars_pointers_and_views() {
    let m = MirModule::default();
    let ps = vec![
        param(I64, ParamMode::Read), param(MirType::Bool, ParamMode::Read), param(named("Pt"), ParamMode::Read), param(named("Pt"), ParamMode::Edit),
        param(MirType::Float64, ParamMode::Edit), param(MirType::Slice(Box::new(MirType::Float64)), ParamMode::Read), param(MirType::StrSlice, ParamMode::Read),
        param(MirType::Array(Box::new(I64), 4), ParamMode::Take),
    ];
    let want = vec![
        FfiArgStep::Scalar(I64), FfiArgStep::BoolToI64, FfiArgStep::ReadRecordPtr, FfiArgStep::EditRecordPtr, FfiArgStep::EditRecordPtr,
        FfiArgStep::SlicePtrLen, FfiArgStep::StrSlicePtrLen, FfiArgStep::ReadRecordPtr,
    ];
    let plan = ffi_call_plan(&m, &ext(ps, MirType::Unit));
    assert_eq!(plan, FfiCallPlan { params: want, ret: FfiRetStep::Void });
    assert_eq!(plan.params.iter().filter(|s| s.is_ptr_len()).count(), 2);
}

// @sace-calls ffi_call_plan
// @sace-calls status_module
// @sace-calls status
// @sace-calls ext
/// Results: direct scalars, canonical `Bool`, `sret` aggregates, `Option` / `Result` statuses.
#[test]
fn ffi_results_decode_scalars_bools_sret_and_status() {
    let m = status_module();
    let ret = |ty: MirType| ffi_call_plan(&m, &ext(vec![], ty));
    assert_eq!(ret(MirType::Float32), FfiCallPlan { params: vec![], ret: FfiRetStep::DirectScalar });
    assert_eq!(ret(MirType::Bool), FfiCallPlan { params: vec![], ret: FfiRetStep::CanonicalizeBool });
    assert_eq!(ret(named("Pt")), FfiCallPlan { params: vec![FfiArgStep::SretPtr], ret: FfiRetStep::FromSret });
    assert_eq!(ret(named("Shape")), FfiCallPlan { params: vec![FfiArgStep::SretPtr], ret: FfiRetStep::FromSret });
    let out = MirField { name: "value".into(), ty: I64, offset: 8 };
    let opt = FfiStatus { ok_tag: 0, fail_tag: 1, out: out.clone(), code: None };
    assert_eq!(ret(MirType::Choice("__sal_opt_Int".into())), FfiCallPlan { params: vec![FfiArgStep::OutPtr], ret: FfiRetStep::StatusOption(opt.clone()) });
    let code = Some(MirField { name: "error".into(), ty: MirType::Int(Int32), offset: 8 });
    let res = ret(MirType::Choice("__sal_res_Int_Int32".into()));
    assert_eq!(res.ret.status(), Some(&FfiStatus { ok_tag: 0, fail_tag: 1, out, code }));
    assert!(matches!(res.ret, FfiRetStep::StatusResult(_)) && res.params == [FfiArgStep::OutPtr]);
    assert_eq!(FfiRetStep::StatusOption(opt).status().map(|s| s.fail_tag), Some(1));
    assert_eq!(FfiRetStep::FromSret.status(), None);
}

// @sace-calls ffi_value_checks
/// Foreign-written values: choice tags are checked through records and (looped) arrays; values
/// without a choice need no check at all.
#[test]
fn ffi_value_checks_cover_choice_tags_in_records_and_arrays() -> Result<(), String> {
    let src = "choice Mode\n  Fast\n  Slow\n  Off\nend\nrecord Cfg\n  id: Int32\n  mode: Mode\n  modes: Array<Mode, 4>\n  xs: Array<Int, 2>\n  on: Bool\nend\n\
        function f() returns Int do return 0 end\n";
    let mir = lower_module_to_mir(&parse_module(src).map_err(|e| e.to_string())?, None).map_err(|e| e.to_string())?;
    let mode = MirType::Choice("Mode".into());
    let tag = |offset| FfiCheck::Tag { offset, ty: mode.clone(), variants: 3 };
    assert_eq!(ffi_value_checks(&mir, &mode), [tag(0)]);
    for plain in [I64, MirType::Bool, MirType::Array(Box::new(I64), 8), named("Pt")] {
        assert_eq!(ffi_value_checks(&mir, &plain), [], "{plain:?}");
    }
    let cfg = mir.records.get("Cfg").ok_or("missing Cfg")?;
    let at = |n: &str| cfg.fields.iter().find(|f| f.name == n).map_or(u32::MAX, |f| f.offset);
    let modes = FfiCheck::Array { offset: at("modes"), len: 4, stride: mir.size_of(&mode), each: vec![tag(0)] };
    assert_eq!(ffi_value_checks(&mir, &MirType::Record("Cfg".into())), [tag(at("mode")), modes.clone()]);
    let nested = FfiCheck::Array { offset: 0, len: 2, stride: mir.size_of(&MirType::Record("Cfg".into())), each: vec![tag(at("mode")), modes] };
    assert_eq!(ffi_value_checks(&mir, &MirType::Array(Box::new(MirType::Record("Cfg".into())), 2)), [nested]);
    Ok(())
}
