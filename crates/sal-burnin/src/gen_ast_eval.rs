//! AST types, exact deterministic Rust reference evaluator, and SAL renderer for `AstProgram`.

use sal_core::numeric::Decimal128;
use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::fmt::Write as _;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AstType { Int, Bool, Decimal, Unit(usize), Record(usize), Choice(usize) }

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IntOp { Add, Sub, Mul, Div, Rem }

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DecOp { Add, Sub, Mul }

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CmpOp { Eq, Ne, Lt, Le, Gt, Ge }

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BoolOp { And, Or }

#[derive(Debug, Clone)]
pub struct FieldDef { pub name: String, pub ty: AstType }

#[derive(Debug, Clone)]
pub struct RecordDef { pub name: String, pub fields: Vec<FieldDef> }

#[derive(Debug, Clone)]
pub struct VariantDef { pub name: String, pub fields: Vec<FieldDef> }

#[derive(Debug, Clone)]
pub struct ChoiceDef { pub name: String, pub variants: Vec<VariantDef> }

#[derive(Debug, Clone)]
pub struct ParamDef { pub name: String, pub ty: AstType, pub is_edit: bool }

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Place { pub root: String, pub fields: Vec<String> }

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CallArgNode { Value(AstExpr), Edit(Place) }

#[derive(Debug, Clone)]
pub struct ChoiceArm { pub variant: usize, pub bindings: Vec<String>, pub body: Vec<AstStmt> }

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AstExpr {
    IntLit(i64), BoolLit(bool), DecLit(i64, u8), Var(String),
    Field(Box<AstExpr>, String), UnitWrap(usize, Box<AstExpr>), UnitUnwrap(Box<AstExpr>),
    DecToInt(Box<AstExpr>), IntToDec(Box<AstExpr>),
    RecordCtor(usize, Vec<(String, AstExpr)>),
    VariantCtor { choice: usize, variant: usize, args: Vec<(String, AstExpr)> },
    IntNeg(Box<AstExpr>), IntBin(IntOp, Box<AstExpr>, Box<AstExpr>),
    DecNeg(Box<AstExpr>), DecBin(DecOp, Box<AstExpr>, Box<AstExpr>),
    IntCmp(CmpOp, Box<AstExpr>, Box<AstExpr>), DecCmp(CmpOp, Box<AstExpr>, Box<AstExpr>),
    BoolNot(Box<AstExpr>), BoolBin(BoolOp, Box<AstExpr>, Box<AstExpr>),
    Call { fn_idx: usize, args: Vec<CallArgNode> },
}

#[derive(Debug, Clone)]
pub enum AstStmt {
    Let { name: String, mutable: bool, ty: AstType, rhs: AstExpr },
    Assign { place: Place, rhs: AstExpr },
    CallVoid { fn_idx: usize, args: Vec<CallArgNode> },
    If { cond: AstExpr, then_body: Vec<AstStmt>, else_body: Vec<AstStmt> },
    While { idx: String, bound: i64, body: Vec<AstStmt> },
    MatchChoice { scrutinee: AstExpr, choice: usize, arms: Vec<ChoiceArm> },
    MatchInt { scrutinee: AstExpr, arms: Vec<(i64, Vec<AstStmt>)>, else_body: Vec<AstStmt> },
    Return(Option<AstExpr>),
}

#[derive(Debug, Clone)]
pub struct FnDef {
    pub name: String, pub params: Vec<ParamDef>, pub ret: Option<AstType>,
    pub alloc_effect: bool, pub body: Vec<AstStmt>,
}

#[derive(Debug, Clone)]
pub struct AstProgram {
    pub seed: u64, pub use_decimal: bool, pub has_scalar_edit: bool, pub allow_traps: bool,
    pub units: Vec<String>, pub records: Vec<RecordDef>, pub choices: Vec<ChoiceDef>,
    pub helpers: Vec<FnDef>, pub entry: FnDef,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EvalTrap { IntOverflow, DivByZero, DecimalArith, CastOverflow, Internal }

#[derive(Debug, Clone, PartialEq, Eq)]
enum Val {
    Int(i64), Bool(bool), Dec(Decimal128), Unit(i64),
    Record(BTreeMap<String, Val>), Choice(usize, Vec<Val>), Void,
}

enum Flow { Continue, Return(Val) }

type EnvFrames = Vec<BTreeMap<String, Val>>;

fn env_define(frames: &mut EnvFrames, name: String, val: Val) {
    if let Some(top) = frames.last_mut() { top.insert(name, val); }
}

fn env_get(frames: &EnvFrames, name: &str) -> Result<Val, EvalTrap> {
    frames.iter().rev().find_map(|f| f.get(name).cloned()).ok_or(EvalTrap::Internal)
}

fn env_get_place(frames: &EnvFrames, place: &Place) -> Result<Val, EvalTrap> {
    let mut cur = env_get(frames, &place.root)?;
    for f in &place.fields {
        let Val::Record(map) = cur else { return Err(EvalTrap::Internal); };
        cur = map.get(f).cloned().ok_or(EvalTrap::Internal)?;
    }
    Ok(cur)
}

fn set_path(slot: &mut Val, fields: &[String], val: Val) -> Result<(), EvalTrap> {
    let Some((first, rest)) = fields.split_first() else { *slot = val; return Ok(()); };
    let Val::Record(map) = slot else { return Err(EvalTrap::Internal); };
    set_path(map.get_mut(first).ok_or(EvalTrap::Internal)?, rest, val)
}

fn env_set_place(frames: &mut EnvFrames, place: &Place, val: Val) -> Result<(), EvalTrap> {
    for frame in frames.iter_mut().rev() {
        if let Some(slot) = frame.get_mut(&place.root) { return set_path(slot, &place.fields, val); }
    }
    Err(EvalTrap::Internal)
}

fn as_int(v: Val) -> Result<i64, EvalTrap> { match v { Val::Int(n) => Ok(n), _ => Err(EvalTrap::Internal) } }
fn as_bool(v: Val) -> Result<bool, EvalTrap> { match v { Val::Bool(b) => Ok(b), _ => Err(EvalTrap::Internal) } }
fn as_dec(v: Val) -> Result<Decimal128, EvalTrap> { match v { Val::Dec(d) => Ok(d), _ => Err(EvalTrap::Internal) } }

fn apply_cmp(op: CmpOp, ord: Ordering) -> bool {
    match op {
        CmpOp::Eq => ord == Ordering::Equal, CmpOp::Ne => ord != Ordering::Equal,
        CmpOp::Lt => ord == Ordering::Less, CmpOp::Le => ord != Ordering::Greater,
        CmpOp::Gt => ord == Ordering::Greater, CmpOp::Ge => ord != Ordering::Less,
    }
}

fn eval_call(prog: &AstProgram, fn_idx: usize, args: &[CallArgNode], env: &mut EnvFrames) -> Result<Val, EvalTrap> {
    let f = &prog.helpers[fn_idx];
    let (mut arg_vals, mut edits) = (Vec::with_capacity(args.len()), Vec::new());
    for (p, a) in f.params.iter().zip(args.iter()) {
        match a {
            CallArgNode::Value(e) => arg_vals.push((p.name.clone(), eval_expr(prog, e, env)?)),
            CallArgNode::Edit(pl) => {
                arg_vals.push((p.name.clone(), env_get_place(env, pl)?));
                edits.push((p.name.clone(), pl.clone()));
            }
        }
    }
    let mut callee_env: EnvFrames = vec![BTreeMap::new()];
    for (name, val) in arg_vals { env_define(&mut callee_env, name, val); }
    let ret_val = match eval_stmts(prog, &f.body, &mut callee_env)? { Flow::Return(v) => v, Flow::Continue => Val::Void };
    for (pname, place) in edits { env_set_place(env, &place, env_get(&callee_env, &pname)?)?; }
    Ok(ret_val)
}

fn eval_expr(prog: &AstProgram, expr: &AstExpr, env: &mut EnvFrames) -> Result<Val, EvalTrap> {
    match expr {
        AstExpr::IntLit(n) => Ok(Val::Int(*n)),
        AstExpr::BoolLit(b) => Ok(Val::Bool(*b)),
        AstExpr::DecLit(m, s) => Decimal128::from_scaled(i128::from(*m), *s).map(Val::Dec).map_err(|_| EvalTrap::DecimalArith),
        AstExpr::Var(v) => env_get(env, v),
        AstExpr::Field(base, field) => match eval_expr(prog, base, env)? {
            Val::Record(map) => map.get(field).cloned().ok_or(EvalTrap::Internal),
            _ => Err(EvalTrap::Internal),
        },
        AstExpr::UnitWrap(_, e) => Ok(Val::Unit(as_int(eval_expr(prog, e, env)?)?)),
        AstExpr::UnitUnwrap(e) => match eval_expr(prog, e, env)? { Val::Unit(n) => Ok(Val::Int(n)), _ => Err(EvalTrap::Internal) },
        AstExpr::DecToInt(e) => {
            let d = as_dec(eval_expr(prog, e, env)?)?;
            let ten = Decimal128::from_scaled(100, 1).map_err(|_| EvalTrap::DecimalArith)?;
            d.checked_mul(ten).map_err(|_| EvalTrap::DecimalArith)?.to_i64_checked().map(Val::Int).map_err(|_| EvalTrap::CastOverflow)
        }
        AstExpr::IntToDec(e) => Ok(Val::Dec(Decimal128::from_int(as_int(eval_expr(prog, e, env)?)?))),
        AstExpr::RecordCtor(_, args) => {
            let mut map = BTreeMap::new();
            for (k, v) in args { map.insert(k.clone(), eval_expr(prog, v, env)?); }
            Ok(Val::Record(map))
        }
        AstExpr::VariantCtor { variant, args, .. } => {
            let mut vals = Vec::with_capacity(args.len());
            for (_, v) in args { vals.push(eval_expr(prog, v, env)?); }
            Ok(Val::Choice(*variant, vals))
        }
        AstExpr::IntNeg(e) => as_int(eval_expr(prog, e, env)?)?.checked_neg().map(Val::Int).ok_or(EvalTrap::IntOverflow),
        AstExpr::IntBin(op, l, r) => {
            let (lv, rv) = (as_int(eval_expr(prog, l, env)?)?, as_int(eval_expr(prog, r, env)?)?);
            let res = match op {
                IntOp::Add => lv.checked_add(rv).ok_or(EvalTrap::IntOverflow),
                IntOp::Sub => lv.checked_sub(rv).ok_or(EvalTrap::IntOverflow),
                IntOp::Mul => lv.checked_mul(rv).ok_or(EvalTrap::IntOverflow),
                IntOp::Div if rv == 0 => Err(EvalTrap::DivByZero),
                IntOp::Div => lv.checked_div(rv).ok_or(EvalTrap::IntOverflow),
                IntOp::Rem if rv == 0 => Err(EvalTrap::DivByZero),
                IntOp::Rem => lv.checked_rem(rv).ok_or(EvalTrap::IntOverflow),
            }?;
            Ok(Val::Int(res))
        }
        AstExpr::DecNeg(e) => Decimal128::from_int(0).checked_sub(as_dec(eval_expr(prog, e, env)?)?).map(Val::Dec).map_err(|_| EvalTrap::DecimalArith),
        AstExpr::DecBin(op, l, r) => {
            let (ld, rd) = (as_dec(eval_expr(prog, l, env)?)?, as_dec(eval_expr(prog, r, env)?)?);
            let res = match op { DecOp::Add => ld.checked_add(rd), DecOp::Sub => ld.checked_sub(rd), DecOp::Mul => ld.checked_mul(rd) };
            res.map(Val::Dec).map_err(|_| EvalTrap::DecimalArith)
        }
        AstExpr::IntCmp(op, l, r) => Ok(Val::Bool(apply_cmp(*op, as_int(eval_expr(prog, l, env)?)?.cmp(&as_int(eval_expr(prog, r, env)?)?)))),
        AstExpr::DecCmp(op, l, r) => Ok(Val::Bool(apply_cmp(*op, as_dec(eval_expr(prog, l, env)?)?.cmp_val(as_dec(eval_expr(prog, r, env)?)?)))),
        AstExpr::BoolNot(e) => Ok(Val::Bool(!as_bool(eval_expr(prog, e, env)?)?)),
        AstExpr::BoolBin(BoolOp::And, l, r) => if !as_bool(eval_expr(prog, l, env)?)? { Ok(Val::Bool(false)) } else { Ok(Val::Bool(as_bool(eval_expr(prog, r, env)?)?)) },
        AstExpr::BoolBin(BoolOp::Or, l, r) => if as_bool(eval_expr(prog, l, env)?)? { Ok(Val::Bool(true)) } else { Ok(Val::Bool(as_bool(eval_expr(prog, r, env)?)?)) },
        AstExpr::Call { fn_idx, args } => eval_call(prog, *fn_idx, args, env),
    }
}

fn eval_scoped(prog: &AstProgram, body: &[AstStmt], env: &mut EnvFrames) -> Result<Flow, EvalTrap> {
    env.push(BTreeMap::new());
    let fl = eval_stmts(prog, body, env);
    let _ = env.pop();
    fl
}

fn eval_stmts(prog: &AstProgram, stmts: &[AstStmt], env: &mut EnvFrames) -> Result<Flow, EvalTrap> {
    for st in stmts {
        match st {
            AstStmt::Let { name, rhs, .. } => { let v = eval_expr(prog, rhs, env)?; env_define(env, name.clone(), v); }
            AstStmt::Assign { place, rhs } => { let v = eval_expr(prog, rhs, env)?; env_set_place(env, place, v)?; }
            AstStmt::CallVoid { fn_idx, args } => { let _ = eval_call(prog, *fn_idx, args, env)?; }
            AstStmt::If { cond, then_body, else_body } => {
                let chosen = if as_bool(eval_expr(prog, cond, env)?)? { then_body } else { else_body };
                if let Flow::Return(v) = eval_scoped(prog, chosen, env)? { return Ok(Flow::Return(v)); }
            }
            AstStmt::While { idx, bound, body } => {
                let mut i = 0i64;
                while i < *bound {
                    env.push(BTreeMap::new()); env_define(env, idx.clone(), Val::Int(i));
                    let fl = eval_stmts(prog, body, env); let _ = env.pop();
                    if let Flow::Return(v) = fl? { return Ok(Flow::Return(v)); }
                    i = i.checked_add(1).ok_or(EvalTrap::IntOverflow)?;
                }
            }
            AstStmt::MatchChoice { scrutinee, arms, .. } => {
                let Val::Choice(vidx, vals) = eval_expr(prog, scrutinee, env)? else { return Err(EvalTrap::Internal); };
                let arm = arms.iter().find(|a| a.variant == vidx).ok_or(EvalTrap::Internal)?;
                env.push(BTreeMap::new());
                for (b, val) in arm.bindings.iter().zip(vals) { env_define(env, b.clone(), val); }
                let fl = eval_stmts(prog, &arm.body, env); let _ = env.pop();
                if let Flow::Return(v) = fl? { return Ok(Flow::Return(v)); }
            }
            AstStmt::MatchInt { scrutinee, arms, else_body } => {
                let sv = as_int(eval_expr(prog, scrutinee, env)?)?;
                let chosen = arms.iter().find(|(k, _)| *k == sv).map_or(else_body.as_slice(), |(_, b)| b.as_slice());
                if let Flow::Return(v) = eval_scoped(prog, chosen, env)? { return Ok(Flow::Return(v)); }
            }
            AstStmt::Return(opt) => return Ok(Flow::Return(match opt { Some(e) => eval_expr(prog, e, env)?, None => Val::Void })),
        }
    }
    Ok(Flow::Continue)
}

/// Evaluate `prog.entry()` with exact SAL checked & MVS semantics.
pub fn eval_ast_program(prog: &AstProgram) -> Result<i64, EvalTrap> {
    let mut env: EnvFrames = vec![BTreeMap::new()];
    match eval_stmts(prog, &prog.entry.body, &mut env)? { Flow::Return(v) => as_int(v), Flow::Continue => Err(EvalTrap::Internal) }
}

fn fmt_ty(prog: &AstProgram, ty: AstType) -> String {
    match ty {
        AstType::Int => "Int".to_string(), AstType::Bool => "Bool".to_string(), AstType::Decimal => "Decimal".to_string(),
        AstType::Unit(u) => prog.units[u].clone(), AstType::Record(r) => prog.records[r].name.clone(), AstType::Choice(c) => prog.choices[c].name.clone(),
    }
}

fn fmt_dec_lit(m: i64, scale: u8) -> String {
    let (sign, abs, pow) = (if m < 0 { "-" } else { "" }, m.unsigned_abs(), 10u64.pow(u32::from(scale)));
    if scale == 0 { format!("{sign}{abs}.0") } else { format!("{sign}{}.{:0w$}", abs / pow, abs % pow, w = usize::from(scale)) }
}

fn write_place(p: &Place, out: &mut String) {
    out.push_str(&p.root);
    for f in &p.fields { let _ = write!(out, ".{f}"); }
}

fn write_named_args(prog: &AstProgram, args: &[(String, AstExpr)], out: &mut String) {
    for (i, (k, v)) in args.iter().enumerate() {
        if i > 0 { out.push_str(", "); }
        let _ = write!(out, "{k}: "); write_expr(prog, v, out);
    }
}

fn write_call_args(prog: &AstProgram, args: &[CallArgNode], out: &mut String) {
    for (i, a) in args.iter().enumerate() {
        if i > 0 { out.push_str(", "); }
        match a { CallArgNode::Value(e) => write_expr(prog, e, out), CallArgNode::Edit(p) => { out.push_str("edit "); write_place(p, out); } }
    }
}

fn write_expr(prog: &AstProgram, expr: &AstExpr, out: &mut String) {
    match expr {
        AstExpr::IntLit(n) if *n < 0 => { let _ = write!(out, "({n})"); }
        AstExpr::IntLit(n) => { let _ = write!(out, "{n}"); }
        AstExpr::BoolLit(b) => out.push_str(if *b { "true" } else { "false" }),
        AstExpr::DecLit(m, s) => { let _ = write!(out, "({} as Decimal)", fmt_dec_lit(*m, *s)); }
        AstExpr::Var(v) => out.push_str(v),
        AstExpr::Field(b, f) => { write_expr(prog, b, out); let _ = write!(out, ".{f}"); }
        AstExpr::UnitWrap(u, e) => { out.push('('); write_expr(prog, e, out); let _ = write!(out, " as {})", prog.units[*u]); }
        AstExpr::UnitUnwrap(e) => { out.push('('); write_expr(prog, e, out); out.push_str(" as Int)"); }
        AstExpr::DecToInt(e) => { out.push_str("(("); write_expr(prog, e, out); out.push_str(" * (10.0 as Decimal)) as Int)"); }
        AstExpr::IntToDec(e) => { out.push('('); write_expr(prog, e, out); out.push_str(" as Decimal)"); }
        AstExpr::RecordCtor(r, args) => { let _ = write!(out, "{}(", prog.records[*r].name); write_named_args(prog, args, out); out.push(')'); }
        AstExpr::VariantCtor { choice, variant, args } => {
            out.push_str(&prog.choices[*choice].variants[*variant].name);
            if !args.is_empty() { out.push('('); write_named_args(prog, args, out); out.push(')'); }
        }
        AstExpr::IntNeg(e) | AstExpr::DecNeg(e) => { out.push_str("(-"); write_expr(prog, e, out); out.push(')'); }
        AstExpr::IntBin(op, l, r) => {
            let s = match op { IntOp::Add => "+", IntOp::Sub => "-", IntOp::Mul => "*", IntOp::Div => "/", IntOp::Rem => "%" };
            out.push('('); write_expr(prog, l, out); let _ = write!(out, " {s} "); write_expr(prog, r, out); out.push(')');
        }
        AstExpr::DecBin(op, l, r) => {
            let s = match op { DecOp::Add => "+", DecOp::Sub => "-", DecOp::Mul => "*" };
            out.push('('); write_expr(prog, l, out); let _ = write!(out, " {s} "); write_expr(prog, r, out); out.push(')');
        }
        AstExpr::IntCmp(op, l, r) | AstExpr::DecCmp(op, l, r) => {
            let s = match op { CmpOp::Eq => "==", CmpOp::Ne => "!=", CmpOp::Lt => "<", CmpOp::Le => "<=", CmpOp::Gt => ">", CmpOp::Ge => ">=" };
            out.push('('); write_expr(prog, l, out); let _ = write!(out, " {s} "); write_expr(prog, r, out); out.push(')');
        }
        AstExpr::BoolNot(e) => { out.push_str("(not "); write_expr(prog, e, out); out.push(')'); }
        AstExpr::BoolBin(op, l, r) => {
            let s = match op { BoolOp::And => "and", BoolOp::Or => "or" };
            out.push('('); write_expr(prog, l, out); let _ = write!(out, " {s} "); write_expr(prog, r, out); out.push(')');
        }
        AstExpr::Call { fn_idx, args } => { let _ = write!(out, "{}(", prog.helpers[*fn_idx].name); write_call_args(prog, args, out); out.push(')'); }
    }
}

fn write_stmts(prog: &AstProgram, stmts: &[AstStmt], indent: usize, out: &mut String) {
    let pad = " ".repeat(indent);
    for st in stmts {
        match st {
            AstStmt::Let { name, mutable, ty, rhs } => {
                let kw = if *mutable { "var" } else { "let" };
                let _ = write!(out, "{pad}{kw} {name}: {} = ", fmt_ty(prog, *ty));
                write_expr(prog, rhs, out); out.push('\n');
            }
            AstStmt::Assign { place, rhs } => { out.push_str(&pad); write_place(place, out); out.push_str(" = "); write_expr(prog, rhs, out); out.push('\n'); }
            AstStmt::CallVoid { fn_idx, args } => { let _ = write!(out, "{pad}{}(", prog.helpers[*fn_idx].name); write_call_args(prog, args, out); out.push_str(")\n"); }
            AstStmt::If { cond, then_body, else_body } => {
                let _ = write!(out, "{pad}if "); write_expr(prog, cond, out); out.push('\n');
                write_stmts(prog, then_body, indent + 2, out);
                if !else_body.is_empty() { let _ = writeln!(out, "{pad}else"); write_stmts(prog, else_body, indent + 2, out); }
                let _ = writeln!(out, "{pad}end");
            }
            AstStmt::While { idx, bound, body } => {
                let _ = writeln!(out, "{pad}var {idx}: Int = 0\n{pad}while {idx} < {bound}");
                write_stmts(prog, body, indent + 2, out);
                let _ = writeln!(out, "{pad}  {idx} = {idx} + 1\n{pad}end");
            }
            AstStmt::MatchChoice { scrutinee, choice, arms } => {
                let _ = write!(out, "{pad}match "); write_expr(prog, scrutinee, out); out.push('\n');
                for arm in arms {
                    let vn = &prog.choices[*choice].variants[arm.variant].name;
                    if arm.bindings.is_empty() { let _ = writeln!(out, "{pad}  case {vn}"); }
                    else { let _ = writeln!(out, "{pad}  case {vn}({})", arm.bindings.join(", ")); }
                    write_stmts(prog, &arm.body, indent + 4, out);
                }
                let _ = writeln!(out, "{pad}end");
            }
            AstStmt::MatchInt { scrutinee, arms, else_body } => {
                let _ = write!(out, "{pad}match "); write_expr(prog, scrutinee, out); out.push('\n');
                for (k, body) in arms { let _ = writeln!(out, "{pad}  case {k}"); write_stmts(prog, body, indent + 4, out); }
                let _ = writeln!(out, "{pad}  else"); write_stmts(prog, else_body, indent + 4, out);
                let _ = writeln!(out, "{pad}end");
            }
            AstStmt::Return(None) => { let _ = writeln!(out, "{pad}return"); }
            AstStmt::Return(Some(e)) => { let _ = write!(out, "{pad}return "); write_expr(prog, e, out); out.push('\n'); }
        }
    }
}

fn write_fn(prog: &AstProgram, f: &FnDef, out: &mut String) {
    let _ = write!(out, "function {}(", f.name);
    for (i, p) in f.params.iter().enumerate() {
        if i > 0 { out.push_str(", "); }
        if p.is_edit { out.push_str("edit "); }
        let _ = write!(out, "{}: {}", p.name, fmt_ty(prog, p.ty));
    }
    let ret = f.ret.map_or_else(|| "Unit".to_string(), |t| fmt_ty(prog, t));
    let eff = if f.alloc_effect { "[alloc]" } else { "none" };
    let _ = writeln!(out, ") returns {ret}\n  effects {eff}\ndo");
    write_stmts(prog, &f.body, 2, out);
    out.push_str("end\n\n");
}

/// Render an `AstProgram` into valid SAL source text.
#[must_use]
pub fn render_ast_program(prog: &AstProgram) -> String {
    let mut out = String::new();
    for u in &prog.units { let _ = writeln!(out, "unit {u}: Int\n"); }
    for r in &prog.records {
        let _ = writeln!(out, "record {}", r.name);
        for f in &r.fields { let _ = writeln!(out, "  {}: {}", f.name, fmt_ty(prog, f.ty)); }
        out.push_str("end\n\n");
    }
    for c in &prog.choices {
        let _ = writeln!(out, "choice {}", c.name);
        for v in &c.variants {
            if v.fields.is_empty() { let _ = writeln!(out, "  {}", v.name); }
            else {
                let fs: Vec<String> = v.fields.iter().map(|f| format!("{}: {}", f.name, fmt_ty(prog, f.ty))).collect();
                let _ = writeln!(out, "  {}({})", v.name, fs.join(", "));
            }
        }
        out.push_str("end\n\n");
    }
    for h in &prog.helpers { write_fn(prog, h, &mut out); }
    write_fn(prog, &prog.entry, &mut out);
    out
}
