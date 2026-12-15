use std::collections::BTreeMap;
use std::fmt::Write as _;

pub struct Rng(u64);

impl Rng {
    pub fn new(seed: u64) -> Self {
        let s = seed ^ 0x9E37_79B9_7F4A_7C15;
        Self(if s == 0 { 1 } else { s })
    }

    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn range(&mut self, bound: usize) -> usize {
        usize::try_from(self.next_u64() % u64::try_from(bound).unwrap_or(1)).unwrap_or(0)
    }

    fn gen_const(&mut self) -> i64 {
        const EDGE: [i64; 10] = [
            0, 1, -1, 7, -13, 1_000_000_007, i64::MAX, i64::MAX - 5, i64::MIN + 1, i64::MIN + 17,
        ];
        match self.range(4) {
            0 => EDGE[self.range(EDGE.len())],
            1 => i64::try_from(self.range(51)).unwrap_or(0) - 25,
            _ => i64::try_from(self.range(2001)).unwrap_or(0) - 1000,
        }
    }
}

#[derive(Clone, Copy)]
pub enum IntOp { Add, Sub, Mul, Div, Rem }

#[derive(Clone, Copy)]
pub enum CmpOp { Eq, Ne, Lt, Le, Gt, Ge }

#[derive(Clone, Copy)]
pub enum LogicOp { And, Or }

pub enum Expr {
    Lit(i64),
    Var(String),
    Neg(Box<Expr>),
    Bin(IntOp, Box<Expr>, Box<Expr>),
    MixCall(Box<Expr>, Box<Expr>),
    CentsCall(Box<Expr>, Box<Expr>),
}

pub enum Cond {
    Cmp(CmpOp, Expr, Expr),
    Logic(LogicOp, Box<Cond>, Box<Cond>),
    Not(Box<Cond>),
}

pub enum Stmt {
    Let { name: String, mutable: bool, expr: Expr },
    Assign { name: String, expr: Expr },
    If { cond: Cond, then_body: Vec<Stmt>, else_body: Vec<Stmt> },
    While { counter: String, limit: i64, body: Vec<Stmt> },
}

pub struct GenProgram {
    mix_bias: i64,
    mix_factor: i64,
    mix_div: i64,
    cents_offset: i64,
    body: Vec<Stmt>,
    ret: Expr,
}

fn gen_expr(rng: &mut Rng, vars: &[String], depth: usize) -> Expr {
    if depth == 0 {
        return if !vars.is_empty() && rng.range(3) != 0 {
            Expr::Var(vars[rng.range(vars.len())].clone())
        } else {
            Expr::Lit(rng.gen_const())
        };
    }
    let sub = |r: &mut Rng| Box::new(gen_expr(r, vars, depth - 1));
    match rng.range(9) {
        0 => Expr::Lit(rng.gen_const()),
        1 if !vars.is_empty() => Expr::Var(vars[rng.range(vars.len())].clone()),
        2 => Expr::Neg(sub(rng)),
        3 => Expr::MixCall(sub(rng), sub(rng)),
        4 => Expr::CentsCall(sub(rng), sub(rng)),
        _ => {
            const OPS: [IntOp; 5] = [IntOp::Add, IntOp::Sub, IntOp::Mul, IntOp::Div, IntOp::Rem];
            let op = OPS[rng.range(OPS.len())];
            Expr::Bin(op, sub(rng), sub(rng))
        }
    }
}

fn gen_cond(rng: &mut Rng, vars: &[String], depth: usize) -> Cond {
    if depth == 0 || rng.range(3) == 0 {
        const CMPS: [CmpOp; 6] = [
            CmpOp::Eq, CmpOp::Ne, CmpOp::Lt, CmpOp::Le, CmpOp::Gt, CmpOp::Ge,
        ];
        return Cond::Cmp(CMPS[rng.range(CMPS.len())], gen_expr(rng, vars, 1), gen_expr(rng, vars, 1));
    }
    match rng.range(3) {
        0 => Cond::Not(Box::new(gen_cond(rng, vars, depth - 1))),
        1 => Cond::Logic(
            LogicOp::And,
            Box::new(gen_cond(rng, vars, depth - 1)),
            Box::new(gen_cond(rng, vars, depth - 1)),
        ),
        _ => Cond::Logic(
            LogicOp::Or,
            Box::new(gen_cond(rng, vars, depth - 1)),
            Box::new(gen_cond(rng, vars, depth - 1)),
        ),
    }
}

fn gen_block(
    rng: &mut Rng,
    all_vars: &[String],
    mut_vars: &[String],
    next_id: &mut usize,
    allow_loop: bool,
    if_depth: usize,
    len: usize,
) -> Vec<Stmt> {
    let mut vars = all_vars.to_vec();
    let mut muts = mut_vars.to_vec();
    let mut stmts = Vec::with_capacity(len);
    for _ in 0..len {
        let choices = if allow_loop { 5 } else if if_depth > 0 { 4 } else { 2 };
        match rng.range(choices) {
            0 => {
                let name = format!("v{}", *next_id);
                *next_id += 1;
                let mutable = rng.range(2) == 0;
                let expr = gen_expr(rng, &vars, 2);
                stmts.push(Stmt::Let { name: name.clone(), mutable, expr });
                vars.push(name.clone());
                if mutable {
                    muts.push(name);
                }
            }
            1 if !muts.is_empty() => {
                let name = muts[rng.range(muts.len())].clone();
                let expr = gen_expr(rng, &vars, 2);
                stmts.push(Stmt::Assign { name, expr });
            }
            2 | 3 if if_depth > 0 => {
                let cond = gen_cond(rng, &vars, 1);
                let then_len = 1 + rng.range(2);
                let then_body =
                    gen_block(rng, &vars, &muts, next_id, false, if_depth - 1, then_len);
                let else_len = 1 + rng.range(2);
                let else_body =
                    gen_block(rng, &vars, &muts, next_id, false, if_depth - 1, else_len);
                stmts.push(Stmt::If { cond, then_body, else_body });
            }
            4 if allow_loop && !muts.is_empty() => {
                let counter = format!("idx{}", *next_id);
                *next_id += 1;
                let limit = i64::try_from(1 + rng.range(6)).unwrap_or(1);
                let mut loop_vars = vars.clone();
                loop_vars.push(counter.clone());
                let body = gen_block(rng, &loop_vars, &muts, next_id, false, 1, 2);
                stmts.push(Stmt::While { counter, limit, body });
            }
            _ => {
                let name = format!("t{}", *next_id);
                *next_id += 1;
                let expr = gen_expr(rng, &vars, 1);
                stmts.push(Stmt::Let { name: name.clone(), mutable: false, expr });
                vars.push(name);
            }
        }
    }
    stmts
}

pub fn generate_program(seed: u64) -> GenProgram {
    const DIVS: [i64; 7] = [2, 3, -3, 5, -7, 11, -13];
    let mut rng = Rng::new(seed);
    let mix_bias = rng.gen_const();
    let mix_factor = i64::try_from(rng.range(19)).unwrap_or(1) - 9;
    let mix_div = DIVS[rng.range(DIVS.len())];
    let cents_offset = i64::try_from(rng.range(101)).unwrap_or(0) - 50;
    let mut next_id = 2usize;
    let vars = vec!["acc0".to_string(), "acc1".to_string()];
    let mut body = vec![
        Stmt::Let { name: "acc0".to_string(), mutable: true, expr: Expr::Lit(rng.gen_const()) },
        Stmt::Let { name: "acc1".to_string(), mutable: true, expr: Expr::Lit(rng.gen_const()) },
    ];
    let block_len = 4 + rng.range(3);
    body.extend(gen_block(&mut rng, &vars, &vars, &mut next_id, true, 2, block_len));
    let ret = gen_expr(&mut rng, &vars, 2);
    GenProgram { mix_bias, mix_factor, mix_div, cents_offset, body, ret }
}

fn render_expr(expr: &Expr, out: &mut String) {
    match expr {
        Expr::Lit(n) if *n < 0 => { let _ = write!(out, "({n})"); }
        Expr::Lit(n) => { let _ = write!(out, "{n}"); }
        Expr::Var(name) => out.push_str(name),
        Expr::Neg(inner) => { out.push_str("(-"); render_expr(inner, out); out.push(')'); }
        Expr::Bin(IntOp::Div, l, r) => {
            out.push_str("safeDiv("); render_expr(l, out); out.push_str(", "); render_expr(r, out); out.push(')');
        }
        Expr::Bin(IntOp::Rem, l, r) => {
            out.push_str("safeRem("); render_expr(l, out); out.push_str(", "); render_expr(r, out); out.push(')');
        }
        Expr::Bin(op, l, r) => {
            let sym = match op { IntOp::Add => "+", IntOp::Sub => "-", _ => "*" };
            out.push('('); render_expr(l, out); let _ = write!(out, " {sym} "); render_expr(r, out); out.push(')');
        }
        Expr::MixCall(a, b) => {
            out.push_str("mix("); render_expr(a, out); out.push_str(", "); render_expr(b, out); out.push(')');
        }
        Expr::CentsCall(a, b) => {
            out.push_str("(centsMix("); render_expr(a, out); out.push_str(" Cents, ");
            render_expr(b, out); out.push_str(" Cents) as Int)");
        }
    }
}

fn render_cond(cond: &Cond, out: &mut String) {
    match cond {
        Cond::Cmp(op, l, r) => {
            let sym = match op {
                CmpOp::Eq => "==", CmpOp::Ne => "!=", CmpOp::Lt => "<",
                CmpOp::Le => "<=", CmpOp::Gt => ">", CmpOp::Ge => ">=",
            };
            out.push('('); render_expr(l, out); let _ = write!(out, " {sym} "); render_expr(r, out); out.push(')');
        }
        Cond::Logic(op, l, r) => {
            let kw = match op { LogicOp::And => "and", LogicOp::Or => "or" };
            out.push('('); render_cond(l, out); let _ = write!(out, " {kw} "); render_cond(r, out); out.push(')');
        }
        Cond::Not(inner) => { out.push_str("(not "); render_cond(inner, out); out.push(')'); }
    }
}

fn render_stmts(stmts: &[Stmt], indent: usize, out: &mut String) {
    let pad = " ".repeat(indent);
    for stmt in stmts {
        match stmt {
            Stmt::Let { name, mutable, expr } => {
                let kw = if *mutable { "var" } else { "let" };
                let _ = write!(out, "{pad}{kw} {name} = ");
                render_expr(expr, out);
                out.push('\n');
            }
            Stmt::Assign { name, expr } => {
                let _ = write!(out, "{pad}{name} = ");
                render_expr(expr, out);
                out.push('\n');
            }
            Stmt::If { cond, then_body, else_body } => {
                let _ = write!(out, "{pad}if ");
                render_cond(cond, out);
                out.push('\n');
                render_stmts(then_body, indent + 2, out);
                let _ = writeln!(out, "{pad}else");
                render_stmts(else_body, indent + 2, out);
                let _ = writeln!(out, "{pad}end");
            }
            Stmt::While { counter, limit, body } => {
                let _ = writeln!(out, "{pad}var {counter} = 0");
                let _ = writeln!(out, "{pad}while {counter} < {limit}");
                render_stmts(body, indent + 2, out);
                let _ = writeln!(out, "{pad}  {counter} = {counter} + 1");
                let _ = writeln!(out, "{pad}end");
            }
        }
    }
}

pub fn render_sal(prog: &GenProgram) -> String {
    let mut out = format!(
        "unit Cents: Int\n\n\
         function safeDiv(a: Int, b: Int) returns Int\ndo\n  if b == 0 or b == -1\n    return a / 3\n  else\n    return a / b\n  end\nend\n\n\
         function safeRem(a: Int, b: Int) returns Int\ndo\n  if b == 0 or b == -1\n    return a % 3\n  else\n    return a % b\n  end\nend\n\n\
         function mix(a: Int, b: Int) returns Int\ndo\n  let p = (a * ({})) + (b / ({}))\n  return p - ({})\nend\n\n\
         function centsMix(a: Cents, b: Cents) returns Cents\ndo\n  let s = a + b\n  let d = -(a - b)\n  if s >= d\n    return s + ({}) Cents\n  else\n    return d - ({}) Cents\n  end\nend\n\n\
         function entry() returns Int\ndo\n",
        prog.mix_factor, prog.mix_div, prog.mix_bias, prog.cents_offset, prog.cents_offset
    );
    render_stmts(&prog.body, 2, &mut out);
    out.push_str("  return ");
    render_expr(&prog.ret, &mut out);
    out.push_str("\nend\n");
    out
}

fn eval_expr(prog: &GenProgram, expr: &Expr, env: &BTreeMap<String, i64>) -> Option<i64> {
    match expr {
        Expr::Lit(n) => Some(*n),
        Expr::Var(name) => Some(env.get(name).copied().unwrap_or(0)),
        Expr::Neg(inner) => eval_expr(prog, inner, env)?.checked_neg(),
        Expr::Bin(op, l, r) => {
            let (lv, rv) = (eval_expr(prog, l, env)?, eval_expr(prog, r, env)?);
            match op {
                IntOp::Add => lv.checked_add(rv),
                IntOp::Sub => lv.checked_sub(rv),
                IntOp::Mul => lv.checked_mul(rv),
                IntOp::Div => if rv == 0 || rv == -1 { lv.checked_div(3) } else { lv.checked_div(rv) },
                IntOp::Rem => if rv == 0 || rv == -1 { lv.checked_rem(3) } else { lv.checked_rem(rv) },
            }
        }
        Expr::MixCall(a, b) => {
            let (av, bv) = (eval_expr(prog, a, env)?, eval_expr(prog, b, env)?);
            let prod = av.checked_mul(prog.mix_factor)?;
            let quot = bv.checked_div(prog.mix_div)?;
            prod.checked_add(quot)?.checked_sub(prog.mix_bias)
        }
        Expr::CentsCall(a, b) => {
            let (av, bv) = (eval_expr(prog, a, env)?, eval_expr(prog, b, env)?);
            let s = av.checked_add(bv)?;
            let d = av.checked_sub(bv)?.checked_neg()?;
            if s >= d { s.checked_add(prog.cents_offset) } else { d.checked_sub(prog.cents_offset) }
        }
    }
}

fn eval_cond(prog: &GenProgram, cond: &Cond, env: &BTreeMap<String, i64>) -> Option<bool> {
    match cond {
        Cond::Cmp(op, l, r) => {
            let (lv, rv) = (eval_expr(prog, l, env)?, eval_expr(prog, r, env)?);
            Some(match op {
                CmpOp::Eq => lv == rv,
                CmpOp::Ne => lv != rv,
                CmpOp::Lt => lv < rv,
                CmpOp::Le => lv <= rv,
                CmpOp::Gt => lv > rv,
                CmpOp::Ge => lv >= rv,
            })
        }
        Cond::Logic(LogicOp::And, l, r) => {
            if !eval_cond(prog, l, env)? { Some(false) } else { eval_cond(prog, r, env) }
        }
        Cond::Logic(LogicOp::Or, l, r) => {
            if eval_cond(prog, l, env)? { Some(true) } else { eval_cond(prog, r, env) }
        }
        Cond::Not(inner) => Some(!eval_cond(prog, inner, env)?),
    }
}

fn eval_stmts(prog: &GenProgram, stmts: &[Stmt], env: &mut BTreeMap<String, i64>) -> Option<()> {
    for stmt in stmts {
        match stmt {
            Stmt::Let { name, expr, .. } | Stmt::Assign { name, expr } => {
                let val = eval_expr(prog, expr, env)?;
                env.insert(name.clone(), val);
            }
            Stmt::If { cond, then_body, else_body } => {
                let branch = if eval_cond(prog, cond, env)? { then_body } else { else_body };
                eval_stmts(prog, branch, env)?;
            }
            Stmt::While { counter, limit, body } => {
                let mut i = 0i64;
                env.insert(counter.clone(), i);
                while i < *limit {
                    eval_stmts(prog, body, env)?;
                    i = i.checked_add(1)?;
                    env.insert(counter.clone(), i);
                }
            }
        }
    }
    Some(())
}

pub fn eval_program(prog: &GenProgram) -> Option<i64> {
    let mut env = BTreeMap::new();
    eval_stmts(prog, &prog.body, &mut env)?;
    eval_expr(prog, &prog.ret, &env)
}
