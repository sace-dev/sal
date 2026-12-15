//! Recursive random WGSL-admissible SAL GPU kernel generator (valid + fail-closed illegal cases).

use crate::rng::Rng;
use std::collections::BTreeSet;
use std::fmt::Write as _;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum GpuTy { I32, U32, F32, Bool, ArrF32, Unit(usize), Rec(usize) }

#[derive(Clone)]
struct GpuField { name: String, ty: GpuTy }

#[derive(Clone)]
struct GpuRec { name: String, fields: Vec<GpuField> }

#[derive(Clone)]
struct GpuParam { name: String, ty: GpuTy, is_edit: bool }

#[derive(Clone)]
struct GpuFnSig { name: String, params: Vec<GpuParam>, ret: Option<GpuTy> }

#[derive(Clone)]
struct GpuVar { name: String, ty: GpuTy, mutable: bool }

pub struct WgslAstCase {
    pub seed: u64,
    pub source: String,
    pub expected_fns: Vec<String>,
}

pub struct WgslIllegalAstCase {
    pub seed: u64,
    pub label: &'static str,
    pub source: String,
}

struct GpuCtx {
    units: Vec<(String, GpuTy)>,
    recs: Vec<GpuRec>,
    fns: Vec<GpuFnSig>,
    seq: usize,
}

fn gpu_fresh(ctx: &mut GpuCtx, pfx: &str) -> String { let id = ctx.seq; ctx.seq += 1; format!("{pfx}{id}") }

fn gpu_ty_name(ctx: &GpuCtx, ty: GpuTy) -> String {
    match ty {
        GpuTy::I32 => "Int32".to_string(),
        GpuTy::U32 => "UInt32".to_string(),
        GpuTy::F32 => "Float32".to_string(),
        GpuTy::Bool => "Bool".to_string(),
        GpuTy::ArrF32 => "Array<Float32, 4>".to_string(),
        GpuTy::Unit(u) => ctx.units[u].0.clone(),
        GpuTy::Rec(r) => ctx.recs[r].name.clone(),
    }
}

fn gpu_collect(ctx: &GpuCtx, root: &str, expr: &str, cur: GpuTy, want: GpuTy, depth: usize, out: &mut Vec<(String, String)>) {
    if cur == want { out.push((root.to_string(), expr.to_string())); }
    if depth < 2 && let GpuTy::Rec(r) = cur {
        for f in &ctx.recs[r].fields {
            gpu_collect(ctx, root, &format!("{expr}.{}", f.name), f.ty, want, depth + 1, out);
        }
    }
}

fn gpu_places(ctx: &GpuCtx, vars: &[GpuVar], want: GpuTy, only_mut: bool, forbid: &BTreeSet<String>) -> Vec<(String, String)> {
    let mut out = Vec::new();
    for v in vars {
        if (only_mut && !v.mutable) || forbid.contains(&v.name) { continue; }
        gpu_collect(ctx, &v.name, &v.name, v.ty, want, 0, &mut out);
    }
    out
}

fn gpu_i32(ctx: &GpuCtx, rng: &mut Rng, vars: &[GpuVar], depth: usize, forbid: &BTreeSet<String>) -> String {
    let ps = gpu_places(ctx, vars, GpuTy::I32, false, forbid);
    let us = gpu_places(ctx, vars, GpuTy::U32, false, forbid);
    let fs = gpu_places(ctx, vars, GpuTy::F32, false, forbid);
    if depth == 0 {
        if !ps.is_empty() && rng.range(3) != 0 { return ps[rng.range(ps.len())].1.clone(); }
        return format!("({} as Int32)", rng.range_i64(-25, 25));
    }
    match rng.range(7) {
        0 if !ps.is_empty() => ps[rng.range(ps.len())].1.clone(),
        1 if !us.is_empty() => format!("({} as Int32)", us[rng.range(us.len())].1),
        2 if !fs.is_empty() => format!("({} as Int32)", fs[rng.range(fs.len())].1),
        3 if !ps.is_empty() => format!("(-{})", ps[rng.range(ps.len())].1),
        _ => {
            const OPS: [&str; 5] = ["+", "-", "*", "/", "%"];
            const DIVS: [i64; 4] = [2, -3, 5, 7];
            let op = OPS[rng.range(OPS.len())];
            let lhs = if !ps.is_empty() { ps[rng.range(ps.len())].1.clone() } else { format!("({} as Int32)", rng.range_i64(-15, 15)) };
            let rhs = if op == "/" || op == "%" { format!("({} as Int32)", DIVS[rng.range(DIVS.len())]) } else { gpu_i32(ctx, rng, vars, depth - 1, forbid) };
            format!("({lhs} {op} {rhs})")
        }
    }
}

fn gpu_u32(ctx: &GpuCtx, rng: &mut Rng, vars: &[GpuVar], depth: usize, forbid: &BTreeSet<String>) -> String {
    let ps = gpu_places(ctx, vars, GpuTy::U32, false, forbid);
    let is = gpu_places(ctx, vars, GpuTy::I32, false, forbid);
    let fs = gpu_places(ctx, vars, GpuTy::F32, false, forbid);
    let arrs = gpu_places(ctx, vars, GpuTy::ArrF32, false, forbid);
    if depth == 0 {
        if !ps.is_empty() && rng.range(3) != 0 { return ps[rng.range(ps.len())].1.clone(); }
        if !arrs.is_empty() && rng.range(3) == 0 { return format!("(arrayLength({}) as UInt32)", arrs[rng.range(arrs.len())].1); }
        return format!("({} as UInt32)", rng.range_i64(0, 30));
    }
    match rng.range(6) {
        0 if !ps.is_empty() => ps[rng.range(ps.len())].1.clone(),
        1 if !is.is_empty() => format!("({} as UInt32)", is[rng.range(is.len())].1),
        2 if !fs.is_empty() => format!("({} as UInt32)", fs[rng.range(fs.len())].1),
        3 if !arrs.is_empty() => format!("(arrayLength({}) as UInt32)", arrs[rng.range(arrs.len())].1),
        _ => {
            const OPS: [&str; 5] = ["+", "-", "*", "/", "%"];
            const DIVS: [i64; 4] = [2, 3, 5, 7];
            let op = OPS[rng.range(OPS.len())];
            let lhs = if !ps.is_empty() { ps[rng.range(ps.len())].1.clone() } else { format!("({} as UInt32)", rng.range_i64(1, 20)) };
            let rhs = if op == "/" || op == "%" { format!("({} as UInt32)", DIVS[rng.range(DIVS.len())]) } else { gpu_u32(ctx, rng, vars, depth - 1, forbid) };
            format!("({lhs} {op} {rhs})")
        }
    }
}

fn gpu_f32(ctx: &GpuCtx, rng: &mut Rng, vars: &[GpuVar], depth: usize, forbid: &BTreeSet<String>) -> String {
    let ps = gpu_places(ctx, vars, GpuTy::F32, false, forbid);
    let is = gpu_places(ctx, vars, GpuTy::I32, false, forbid);
    let us = gpu_places(ctx, vars, GpuTy::U32, false, forbid);
    let arrs = gpu_places(ctx, vars, GpuTy::ArrF32, false, forbid);
    if depth == 0 {
        if !ps.is_empty() && rng.range(3) != 0 { return ps[rng.range(ps.len())].1.clone(); }
        if !arrs.is_empty() && rng.range(3) == 0 { return format!("arrayGet({}, {})", arrs[rng.range(arrs.len())].1, rng.range(4)); }
        return format!("({}.5 as Float32)", rng.range_i64(-15, 15));
    }
    match rng.range(7) {
        0 if !ps.is_empty() => ps[rng.range(ps.len())].1.clone(),
        1 if !is.is_empty() => format!("({} as Float32)", is[rng.range(is.len())].1),
        2 if !us.is_empty() => format!("({} as Float32)", us[rng.range(us.len())].1),
        3 if !arrs.is_empty() => format!("arrayGet({}, {})", arrs[rng.range(arrs.len())].1, rng.range(4)),
        4 => format!("(-({}))", gpu_f32(ctx, rng, vars, depth - 1, forbid)),
        _ => {
            const OPS: [&str; 4] = ["+", "-", "*", "/"];
            let op = OPS[rng.range(OPS.len())];
            let lhs = gpu_f32(ctx, rng, vars, depth - 1, forbid);
            let rhs = if op == "/" { format!("({}.5 as Float32)", rng.range_i64(1, 9)) } else { gpu_f32(ctx, rng, vars, depth - 1, forbid) };
            format!("({lhs} {op} {rhs})")
        }
    }
}

fn gpu_bool(ctx: &GpuCtx, rng: &mut Rng, vars: &[GpuVar], depth: usize, forbid: &BTreeSet<String>) -> String {
    const CMPS: [&str; 6] = ["==", "!=", "<", "<=", ">", ">="];
    let bs = gpu_places(ctx, vars, GpuTy::Bool, false, forbid);
    if depth == 0 {
        if !bs.is_empty() && rng.range(3) == 0 { return bs[rng.range(bs.len())].1.clone(); }
        let cmp = CMPS[rng.range(CMPS.len())];
        return match rng.range(3) {
            0 => format!("({} {cmp} {})", gpu_i32(ctx, rng, vars, 0, forbid), gpu_i32(ctx, rng, vars, 0, forbid)),
            1 => format!("({} {cmp} {})", gpu_u32(ctx, rng, vars, 0, forbid), gpu_u32(ctx, rng, vars, 0, forbid)),
            _ => format!("({} {cmp} {})", gpu_f32(ctx, rng, vars, 0, forbid), gpu_f32(ctx, rng, vars, 0, forbid)),
        };
    }
    match rng.range(4) {
        0 => format!("(not {})", gpu_bool(ctx, rng, vars, depth - 1, forbid)),
        1 => format!("({} and {})", gpu_bool(ctx, rng, vars, depth - 1, forbid), gpu_bool(ctx, rng, vars, depth - 1, forbid)),
        2 => format!("({} or {})", gpu_bool(ctx, rng, vars, depth - 1, forbid), gpu_bool(ctx, rng, vars, depth - 1, forbid)),
        _ => gpu_bool(ctx, rng, vars, 0, forbid),
    }
}

fn gpu_expr(ctx: &GpuCtx, rng: &mut Rng, vars: &[GpuVar], ty: GpuTy, depth: usize, forbid: &BTreeSet<String>) -> String {
    match ty {
        GpuTy::I32 => gpu_i32(ctx, rng, vars, depth, forbid),
        GpuTy::U32 => gpu_u32(ctx, rng, vars, depth, forbid),
        GpuTy::F32 => gpu_f32(ctx, rng, vars, depth, forbid),
        GpuTy::Bool => gpu_bool(ctx, rng, vars, depth, forbid),
        GpuTy::ArrF32 => {
            let ps = gpu_places(ctx, vars, GpuTy::ArrF32, false, forbid);
            if !ps.is_empty() { ps[rng.range(ps.len())].1.clone() } else { "lanes".to_string() }
        }
        GpuTy::Unit(u) => {
            let ps = gpu_places(ctx, vars, ty, false, forbid);
            if !ps.is_empty() && rng.next_bool() { ps[rng.range(ps.len())].1.clone() }
            else { format!("({} as {})", gpu_expr(ctx, rng, vars, ctx.units[u].1, depth.min(1), forbid), ctx.units[u].0) }
        }
        GpuTy::Rec(r) => {
            let ps = gpu_places(ctx, vars, ty, false, forbid);
            if !ps.is_empty() && rng.range(3) == 0 { return ps[rng.range(ps.len())].1.clone(); }
            let args: Vec<String> = ctx.recs[r].fields.iter()
                .map(|f| format!("{}: {}", f.name, gpu_expr(ctx, rng, vars, f.ty, depth.saturating_sub(1), forbid)))
                .collect();
            format!("{}({})", ctx.recs[r].name, args.join(", "))
        }
    }
}

fn gpu_pick_ty(ctx: &GpuCtx, rng: &mut Rng) -> GpuTy {
    let mut pool = vec![GpuTy::I32, GpuTy::U32, GpuTy::F32, GpuTy::Bool];
    for u in 0..ctx.units.len() { pool.push(GpuTy::Unit(u)); }
    for r in 0..ctx.recs.len() { pool.push(GpuTy::Rec(r)); }
    pool[rng.range(pool.len())]
}

fn gpu_emit_block(ctx: &mut GpuCtx, rng: &mut Rng, vars: &mut Vec<GpuVar>, ret: Option<GpuTy>, max_fn: usize, (depth, indent): (usize, usize), out: &mut String) {
    let (pad, empty) = (" ".repeat(indent), BTreeSet::new());
    for _ in 0..(2 + rng.range(2)) {
        match rng.range(if depth > 0 { 6 } else { 3 }) {
            0 => {
                let ty = gpu_pick_ty(ctx, rng);
                let rhs = gpu_expr(ctx, rng, vars, ty, 1, &empty);
                let (name, mutable) = (gpu_fresh(ctx, "g"), rng.next_bool());
                let kw = if mutable { "var" } else { "let" };
                let _ = writeln!(out, "{pad}{kw} {name}: {} = {rhs}", gpu_ty_name(ctx, ty));
                vars.push(GpuVar { name, ty, mutable });
            }
            1 => {
                let mut cands = Vec::new();
                for v in vars.iter().filter(|v| v.mutable) {
                    if v.ty != GpuTy::ArrF32 { cands.push((v.name.clone(), v.ty)); }
                    if let GpuTy::Rec(r) = v.ty {
                        for f in &ctx.recs[r].fields {
                            if f.ty != GpuTy::ArrF32 { cands.push((format!("{}.{}", v.name, f.name), f.ty)); }
                        }
                    }
                }
                if !cands.is_empty() {
                    let (lhs, lty) = &cands[rng.range(cands.len())];
                    let _ = writeln!(out, "{pad}{lhs} = {}", gpu_expr(ctx, rng, vars, *lty, 1, &empty));
                }
            }
            2 if max_fn > 0 => {
                let sig = ctx.fns[rng.range(max_fn)].clone();
                let (mut edit_roots, mut args, mut ok) = (BTreeSet::new(), Vec::with_capacity(sig.params.len()), true);
                for p in &sig.params {
                    if p.is_edit {
                        let cands = gpu_places(ctx, vars, p.ty, true, &edit_roots);
                        if cands.is_empty() { ok = false; break; }
                        let (root, expr) = &cands[rng.range(cands.len())];
                        edit_roots.insert(root.clone());
                        args.push(format!("edit {expr}"));
                    } else { args.push(gpu_expr(ctx, rng, vars, p.ty, 1, &edit_roots)); }
                }
                if ok {
                    if let Some(rty) = sig.ret {
                        let name = gpu_fresh(ctx, "c");
                        let _ = writeln!(out, "{pad}var {name}: {} = {}({})", gpu_ty_name(ctx, rty), sig.name, args.join(", "));
                        vars.push(GpuVar { name, ty: rty, mutable: true });
                    } else { let _ = writeln!(out, "{pad}{}({})", sig.name, args.join(", ")); }
                }
            }
            3 if depth > 0 => {
                let _ = writeln!(out, "{pad}if {}", gpu_bool(ctx, rng, vars, 1, &empty));
                let (mut tv, mut ev) = (vars.clone(), vars.clone());
                gpu_emit_block(ctx, rng, &mut tv, ret, max_fn, (depth - 1, indent + 2), out);
                if rng.range(4) == 0 {
                    match ret {
                        Some(rt) => { let _ = writeln!(out, "{pad}  return {}", gpu_expr(ctx, rng, &tv, rt, 1, &empty)); }
                        None => { let _ = writeln!(out, "{pad}  return"); }
                    }
                }
                let _ = writeln!(out, "{pad}else");
                gpu_emit_block(ctx, rng, &mut ev, ret, max_fn, (depth - 1, indent + 2), out);
                let _ = writeln!(out, "{pad}end");
            }
            4 if depth > 0 => {
                let (idx, bound) = (gpu_fresh(ctx, "wi"), rng.range_i64(1, 5));
                let _ = writeln!(out, "{pad}var {idx}: Int32 = 0\n{pad}while {idx} < {bound}");
                let mut bv = vars.clone();
                bv.push(GpuVar { name: idx.clone(), ty: GpuTy::I32, mutable: false });
                gpu_emit_block(ctx, rng, &mut bv, ret, max_fn, (depth - 1, indent + 2), out);
                let _ = writeln!(out, "{pad}  {idx} = {idx} + (1 as Int32)\n{pad}end");
            }
            _ => {}
        }
    }
}

/// Generate a structurally distinct, pure, acyclic GPU-admissible SAL module for WGSL emission.
pub fn generate_wgsl_ast_case(rng: &mut Rng, seed: u64) -> WgslAstCase {
    let mut ctx = GpuCtx { units: Vec::new(), recs: Vec::new(), fns: Vec::new(), seq: 0 };
    let bases = [GpuTy::F32, GpuTy::I32, GpuTy::U32];
    for u in 0..rng.range(3) { ctx.units.push((format!("GpuUnit{u}"), bases[rng.range(bases.len())])); }
    let has_arr = rng.next_bool();
    for r in 0..(1 + rng.range(2)) {
        let mut fields = vec![
            GpuField { name: "x".to_string(), ty: GpuTy::F32 },
            GpuField { name: "y".to_string(), ty: if r > 0 { GpuTy::Rec(r - 1) } else { GpuTy::I32 } },
        ];
        if rng.next_bool() { fields.push(GpuField { name: "z".to_string(), ty: bases[rng.range(bases.len())] }); }
        if !ctx.units.is_empty() && rng.next_bool() { fields.push(GpuField { name: "u".to_string(), ty: GpuTy::Unit(0) }); }
        ctx.recs.push(GpuRec { name: format!("GpuRec{r}"), fields });
    }

    let mut out = String::new();
    for (uname, bty) in &ctx.units { let _ = writeln!(out, "unit {uname}: {}\n", gpu_ty_name(&ctx, *bty)); }
    for r in &ctx.recs {
        let _ = writeln!(out, "record {}", r.name);
        for f in &r.fields { let _ = writeln!(out, "  {}: {}", f.name, gpu_ty_name(&ctx, f.ty)); }
        out.push_str("end\n\n");
    }

    let mut expected_fns = Vec::new();
    for h in 0..(1 + rng.range(3)) {
        let name = format!("gpuHelper{h}");
        let mut params = Vec::new();
        for pi in 0..(1 + rng.range(3)) {
            let is_edit = pi == 0 && rng.range(3) != 0;
            let ty = if is_edit {
                if rng.next_bool() { GpuTy::Rec(rng.range(ctx.recs.len())) } else { bases[rng.range(bases.len())] }
            } else { gpu_pick_ty(&ctx, rng) };
            params.push(GpuParam { name: format!("p{pi}"), ty, is_edit });
        }
        let ret = if params.iter().any(|p| p.is_edit) && rng.next_bool() { None } else { Some(bases[rng.range(bases.len())]) };
        let sig = GpuFnSig { name: name.clone(), params: params.clone(), ret };
        let pstr: Vec<String> = params.iter().map(|p| {
            if p.is_edit { format!("edit {}: {}", p.name, gpu_ty_name(&ctx, p.ty)) } else { format!("{}: {}", p.name, gpu_ty_name(&ctx, p.ty)) }
        }).collect();
        let rstr = ret.map_or_else(|| "Unit".to_string(), |t| gpu_ty_name(&ctx, t));
        let _ = writeln!(out, "function {name}({}) returns {rstr}\n  effects none\ndo", pstr.join(", "));
        let mut vars: Vec<GpuVar> = params.iter().map(|p| GpuVar { name: p.name.clone(), ty: p.ty, mutable: p.is_edit }).collect();
        gpu_emit_block(&mut ctx, rng, &mut vars, ret, h, (1, 2), &mut out);
        match ret {
            Some(rt) => { let _ = writeln!(out, "  return {}", gpu_expr(&ctx, rng, &vars, rt, 1, &BTreeSet::new())); }
            None => out.push_str("  return\n"),
        }
        out.push_str("end\n\n");
        ctx.fns.push(sig);
        expected_fns.push(name);
    }

    let (kname, kret, seed_rec) = (format!("kernelMain{}", rng.range(100)), bases[rng.range(bases.len())], ctx.recs.len() - 1);
    let mut kparams = vec![
        GpuParam { name: "inRec".to_string(), ty: GpuTy::Rec(seed_rec), is_edit: false },
        GpuParam { name: "idx".to_string(), ty: GpuTy::U32, is_edit: false },
        GpuParam { name: "flag".to_string(), ty: GpuTy::Bool, is_edit: false },
    ];
    if has_arr { kparams.push(GpuParam { name: "lanes".to_string(), ty: GpuTy::ArrF32, is_edit: false }); }
    let kpstr: Vec<String> = kparams.iter().map(|p| format!("{}: {}", p.name, gpu_ty_name(&ctx, p.ty))).collect();
    let _ = writeln!(out, "function {kname}({}) returns {}\n  effects none\ndo", kpstr.join(", "), gpu_ty_name(&ctx, kret));
    let mut kvars: Vec<GpuVar> = kparams.iter().map(|p| GpuVar { name: p.name.clone(), ty: p.ty, mutable: false }).collect();
    let _ = writeln!(out, "  var cur: {} = inRec\n  var si: Int32 = (idx as Int32)\n  var su: UInt32 = idx\n  var sf: Float32 = (idx as Float32)", ctx.recs[seed_rec].name);
    kvars.extend([
        GpuVar { name: "cur".to_string(), ty: GpuTy::Rec(seed_rec), mutable: true },
        GpuVar { name: "si".to_string(), ty: GpuTy::I32, mutable: true },
        GpuVar { name: "su".to_string(), ty: GpuTy::U32, mutable: true },
        GpuVar { name: "sf".to_string(), ty: GpuTy::F32, mutable: true },
    ]);
    let nf = ctx.fns.len();
    gpu_emit_block(&mut ctx, rng, &mut kvars, Some(kret), nf, (2, 2), &mut out);
    let _ = writeln!(out, "  return {}\nend\n", gpu_expr(&ctx, rng, &kvars, kret, 1, &BTreeSet::new()));
    expected_fns.push(kname);

    WgslAstCase { seed, source: out, expected_fns }
}

/// Generate a randomized valid SAL module that violates WGSL GPU rules and must fail closed.
pub fn generate_wgsl_illegal_ast(rng: &mut Rng, seed: u64) -> WgslIllegalAstCase {
    let k = rng.range_i64(1, 50);
    let (label, source) = match rng.range(8) {
        0 => ("wgsl_ast_decimal", format!("record BadRec\n  x: Float32\n  amt: Decimal\nend\nfunction badDec(r: BadRec) returns Decimal\n  effects none\ndo\n  return r.amt + ({k}.5 as Decimal)\nend\n")),
        1 => ("wgsl_ast_string", format!("function badStr(s: String, n: Int32) returns Int32\n  effects none\ndo\n  let copy: String = s\n  return n + ({k} as Int32)\nend\n")),
        2 => {
            const EFFS: [&str; 4] = ["alloc", "io", "log", "net"];
            let eff = EFFS[rng.range(EFFS.len())];
            ("wgsl_ast_effect", format!("function badEff(x: Float32) returns Float32\n  effects [{eff}]\ndo\n  return x + {k}.0\nend\n"))
        }
        3 => {
            const BAD_TYS: [&str; 4] = ["Int", "Float64", "UInt8", "Int16"];
            let bty = BAD_TYS[rng.range(BAD_TYS.len())];
            ("wgsl_ast_scalar_width", format!("function badScalar(x: {bty}) returns {bty}\n  effects none\ndo\n  return x\nend\n"))
        }
        4 => ("wgsl_ast_choice", format!("choice GpuMode\n  Off\n  On(level: Int32)\nend\nfunction badChoice(m: GpuMode) returns Int32\n  effects none\ndo\n  match m\n    case Off\n      return (0 as Int32)\n    case On(lv)\n      return lv + ({k} as Int32)\n  end\n  return (0 as Int32)\nend\n")),
        5 => ("wgsl_ast_extern_fn", format!("extern function gpuHost(x: Int32) returns Int32\n  effects [ffi]\nfunction badExtern(x: Int32) returns Int32\n  effects [ffi]\ndo\n  return gpuHost(x + ({k} as Int32))\nend\n")),
        6 => ("wgsl_ast_direct_rec", format!("function badRec(n: Int32) returns Int32\n  effects none\ndo\n  if n <= (1 as Int32)\n    return ({k} as Int32)\n  end\n  return badRec(n - (1 as Int32))\nend\n")),
        _ => ("wgsl_ast_mutual_rec", format!("function badA(n: Int32) returns Int32\n  effects none\ndo\n  if n <= (0 as Int32)\n    return ({k} as Int32)\n  end\n  return badB(n - (1 as Int32))\nend\nfunction badB(n: Int32) returns Int32\n  effects none\ndo\n  if n <= (0 as Int32)\n    return (1 as Int32)\n  end\n  return badA(n - (1 as Int32))\nend\n")),
    };
    WgslIllegalAstCase { seed, label, source }
}
