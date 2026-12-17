//! A concrete reference interpreter for `FIR` (the semantics every encoder must agree with):
//! two's-complement wrapping primitives, truncating division, and a [`Stop::Trap`] at the
//! first failed check, tagged with the function or law owning the check (site ids are only
//! unique per owner, so `g#s0` in a callee is never mistaken for the caller's `f#s0`). SMT models of function obligations are replayed here (laws replay on
//! the JIT), and the differential encoder check compares encodings against it.

use sal_core::numeric::{Decimal128, IntWidth};
use sal_mir::fir::{FaultKind, FirClause, FirExpr, FirLit, FirModule, FirPattern, FirType, FirVar, SiteId};
use std::collections::BTreeMap;

/// A concrete `FIR` value.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FirVal {
    Unit,
    Bool(bool),
    Int(i128, IntWidth),
    /// A `Decimal`: the runtime's own `Decimal128`, always in normal form.
    Dec(Decimal128),
    /// Record name and fields in declaration order.
    Rec(String, Vec<FirVal>),
    /// Choice name, variant tag, and the variant's fields in declaration order.
    Choice(String, i64, Vec<FirVal>),
    Tuple(Vec<FirVal>),
    Array(Vec<FirVal>),
    /// A slice, or a `FIR` 3.2 `List` / `Bytes` / `String` value (its elements in order).
    Slice(Vec<FirVal>),
}

/// Why evaluation stopped.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Stop {
    /// A failed check: the owning function or law (the one whose body or clause holds the
    /// check), its site, and the fault.
    Trap { owner: String, site: SiteId, fault: FaultKind },
    Fuel,
    Unsupported(String),
}

/// `v` wrapped (two's complement) into `w`.
#[must_use]
pub fn interp_wrap(v: i128, w: IntWidth) -> i128 {
    let bits = w.bit_width();
    if bits == 128 {
        return v;
    }
    let m = v.rem_euclid(1i128 << bits);
    if w.is_signed() && m >= 1i128 << (bits - 1) { m - (1i128 << bits) } else { m }
}

/// Evaluation state: the module, the remaining step budget, and the owner (function or law)
/// of the code being evaluated.
pub struct Interp<'f> {
    pub fir: &'f FirModule,
    pub fuel: u64,
    owner: String,
}

type Env = BTreeMap<FirVar, FirVal>;

fn unsupported<T>(what: impl Into<String>) -> Result<T, Stop> {
    Err(Stop::Unsupported(what.into()))
}

impl<'f> Interp<'f> {
    #[must_use]
    pub const fn new(fir: &'f FirModule) -> Self {
        Self { fir, fuel: 1_000_000, owner: String::new() }
    }

    /// The all-zero value of `ty`.
    ///
    /// # Errors
    /// [`Stop::Unsupported`] for an unknown record or choice.
    pub fn zero(&self, ty: &FirType) -> Result<FirVal, Stop> {
        Ok(match ty {
            FirType::Unit => FirVal::Unit,
            FirType::Bool => FirVal::Bool(false),
            FirType::Int(w) => FirVal::Int(0, *w),
            FirType::Decimal => FirVal::Dec(Decimal128::from_int(0)),
            FirType::Record(n) => {
                let r = self.fir.records.get(n).map_or_else(|| unsupported(format!("record {n}")), Ok)?;
                FirVal::Rec(n.clone(), r.fields.iter().map(|(_, t)| self.zero(t)).collect::<Result<_, _>>()?)
            }
            FirType::Choice(n) => {
                let c = self.fir.choices.get(n).map_or_else(|| unsupported(format!("choice {n}")), Ok)?;
                let v = c.variants.iter().find(|v| v.tag == 0).or_else(|| c.variants.first());
                let v = v.map_or_else(|| unsupported(format!("empty choice {n}")), Ok)?;
                FirVal::Choice(n.clone(), v.tag, v.fields.iter().map(|(_, t)| self.zero(t)).collect::<Result<_, _>>()?)
            }
            FirType::Array(t, n) => FirVal::Array((0..*n).map(|_| self.zero(t)).collect::<Result<_, _>>()?),
            FirType::Slice(_) | FirType::List(_) | FirType::Bytes | FirType::String => FirVal::Slice(Vec::new()),
            FirType::Tuple(ts) => FirVal::Tuple(ts.iter().map(|t| self.zero(t)).collect::<Result<_, _>>()?),
        })
    }

    // @sace-calls eval
    /// Runs function `name`'s body on `args` (its own contract is not checked; callee
    /// `requires` are explicit checks in `FIR`).
    ///
    /// # Errors
    /// The first failed check, fuel exhaustion, or an unsupported construct.
    pub fn call(&mut self, name: &str, args: Vec<FirVal>) -> Result<FirVal, Stop> {
        let fir = self.fir;
        let f = fir.function(name).map_or_else(|| unsupported(format!("no function `{name}`")), Ok)?;
        let mut env: Env = f.params.iter().map(|p| p.bind.var).zip(args).collect();
        let caller = std::mem::replace(&mut self.owner, name.to_string());
        let out = self.eval(&f.body, &mut env);
        self.owner = caller;
        out
    }

    // @sace-calls eval
    /// Evaluates a contract or law clause of `owner` on `args` (bound to the clause's
    /// parameters).
    ///
    /// # Errors
    /// As [`Self::call`].
    pub fn clause(&mut self, owner: &str, c: &FirClause, args: Vec<FirVal>) -> Result<FirVal, Stop> {
        let mut env: Env = c.params.iter().map(|b| b.var).zip(args).collect();
        let caller = std::mem::replace(&mut self.owner, owner.to_string());
        let out = self.eval(&c.body, &mut env);
        self.owner = caller;
        out
    }

    fn field_index(&self, rec: &str, field: &str) -> Result<usize, Stop> {
        let r = self.fir.records.get(rec).map_or_else(|| unsupported(format!("record {rec}")), Ok)?;
        r.fields.iter().position(|(n, _)| n == field).map_or_else(|| unsupported(format!("field {rec}.{field}")), Ok)
    }

    // @sace-calls eval_node
    /// Evaluates `e` in `env`. Tail positions (`let` bodies, taken branches, passed checks,
    /// `ret`) continue the loop instead of recursing, so thousands of sequential statements
    /// never grow the Rust stack; every step still spends one unit of fuel.
    ///
    /// # Errors
    /// As [`Self::call`].
    pub fn eval(&mut self, e: &FirExpr, env: &mut Env) -> Result<FirVal, Stop> {
        let mut e = e;
        loop {
            self.fuel = self.fuel.checked_sub(1).ok_or(Stop::Fuel)?;
            e = match e {
                FirExpr::Let { binds, value, body } => {
                    let v = self.eval(value, env)?;
                    match (binds.as_slice(), v) {
                        ([], _) => {}
                        ([b], v) => {
                            env.insert(b.var, v);
                        }
                        (bs, FirVal::Tuple(vs)) if vs.len() == bs.len() => env.extend(bs.iter().map(|b| b.var).zip(vs)),
                        _ => return unsupported("tuple let arity"),
                    }
                    body
                }
                FirExpr::Ite { cond, then_e, else_e } => match self.eval(cond, env)? {
                    FirVal::Bool(true) => then_e,
                    FirVal::Bool(false) => else_e,
                    _ => return unsupported("non-Bool condition"),
                },
                FirExpr::Check { site, cond, fault, then } => match self.eval(cond, env)? {
                    FirVal::Bool(true) => then,
                    FirVal::Bool(false) => return Err(Stop::Trap { owner: self.owner.clone(), site: *site, fault: *fault }),
                    _ => return unsupported("non-Bool check"),
                },
                FirExpr::Ret(x) => x,
                _ => return self.eval_node(e, env),
            };
        }
    }

    // @sace-calls field_index
    // @sace-calls zero
    // @sace-calls interp_prim
    // @sace-calls interp_match
    // @sace-calls interp_loop
    // @sace-calls interp_ctor
    // @sace-calls call
    // @sace-calls clause
    /// [`Self::eval`] of a node that is not a tail link (its fuel is already spent).
    fn eval_node(&mut self, e: &FirExpr, env: &mut Env) -> Result<FirVal, Stop> {
        match e {
            FirExpr::Lit(FirLit::Unit) => Ok(FirVal::Unit),
            FirExpr::Lit(FirLit::Bool(b)) => Ok(FirVal::Bool(*b)),
            FirExpr::Lit(FirLit::Int(v, w)) => Ok(FirVal::Int(*v, *w)),
            FirExpr::Lit(FirLit::Dec(m, s)) => Decimal128::from_scaled(*m, *s).map(|d| FirVal::Dec(d.normalize())).or_else(|_| unsupported("`Decimal` literal")),
            FirExpr::Var(v) => env.get(v).cloned().map_or_else(|| unsupported(format!("unbound v{}", v.0)), Ok),
            FirExpr::Default(ty) => self.zero(ty),
            FirExpr::Let { .. } | FirExpr::Ite { .. } | FirExpr::Check { .. } | FirExpr::Ret(_) => self.eval(e, env),
            FirExpr::Match { scrutinee, arms } => {
                let s = self.eval(scrutinee, env)?;
                self.interp_match(&s, arms, env)
            }
            FirExpr::Call { callee, args } => {
                let args = args.iter().map(|a| self.eval(a, env)).collect::<Result<Vec<_>, _>>()?;
                self.call(callee, args)
            }
            FirExpr::Requires { callee, clause, args } => {
                let args = args.iter().map(|a| self.eval(a, env)).collect::<Result<Vec<_>, _>>()?;
                let fir = self.fir;
                let f = fir.function(callee).map_or_else(|| unsupported(format!("no function `{callee}`")), Ok)?;
                let c = f.requires.iter().find(|c| c.index == *clause).map_or_else(|| unsupported("requires clause"), Ok)?;
                self.clause(callee, c, args)
            }
            FirExpr::Ctor { ty, variant, fields } => self.interp_ctor(ty, variant.as_ref(), fields, env),
            FirExpr::Field { base, field } => match self.eval(base, env)? {
                FirVal::Rec(n, vs) => {
                    let i = self.field_index(&n, field)?;
                    vs.get(i).cloned().map_or_else(|| unsupported("field index"), Ok)
                }
                _ => unsupported("field of a non-record"),
            },
            FirExpr::With { base, field, value } => match self.eval(base, env)? {
                FirVal::Rec(n, mut vs) => {
                    let v = self.eval(value, env)?;
                    let i = self.field_index(&n, field)?;
                    if let Some(slot) = vs.get_mut(i) {
                        *slot = v;
                    }
                    Ok(FirVal::Rec(n, vs))
                }
                _ => unsupported("with on a non-record"),
            },
            FirExpr::Tuple(es) => Ok(FirVal::Tuple(es.iter().map(|x| self.eval(x, env)).collect::<Result<_, _>>()?)),
            FirExpr::Array(es) => Ok(FirVal::Array(es.iter().map(|x| self.eval(x, env)).collect::<Result<_, _>>()?)),
            FirExpr::Prim { op, args } => {
                let args = args.iter().map(|a| self.eval(a, env)).collect::<Result<Vec<_>, _>>()?;
                crate::interp_prim::interp_prim(*op, &args)
            }
            FirExpr::Forall { .. } | FirExpr::Exists { .. } | FirExpr::While { .. } => unsupported("specification loop or quantifier"),
            FirExpr::ForRange { invariants, .. } if !invariants.is_empty() => unsupported("specification loop or quantifier"),
            FirExpr::ForRange { var, start, end, state, init, body, .. } => {
                let (s, e) = (self.eval(start, env)?, self.eval(end, env)?);
                let init = init.iter().map(|x| self.eval(x, env)).collect::<Result<Vec<_>, _>>()?;
                self.interp_loop(var.var, (s, e), state, init, body, env)
            }
        }
    }

    fn interp_ctor(&mut self, ty: &FirType, variant: Option<&(String, i64)>, fields: &[(String, FirExpr)], env: &mut Env) -> Result<FirVal, Stop> {
        let fir = self.fir;
        let decl: Vec<String> = match (ty, variant) {
            (FirType::Record(n), None) => fir.records.get(n).map(|r| r.fields.iter().map(|f| f.0.clone()).collect()),
            (FirType::Choice(n), Some((v, _))) => fir.choices.get(n).and_then(|c| c.variants.iter().find(|x| &x.name == v)).map(|x| x.fields.iter().map(|f| f.0.clone()).collect()),
            _ => None,
        }
        .map_or_else(|| unsupported(format!("constructor of {ty:?}")), Ok)?;
        let mut vals = Vec::with_capacity(decl.len());
        for name in &decl {
            let e = fields.iter().find(|(n, _)| n == name).map_or_else(|| unsupported(format!("missing field {name}")), |(_, e)| Ok(e))?;
            vals.push(self.eval(e, env)?);
        }
        Ok(match (ty, variant) {
            (FirType::Choice(n), Some((_, tag))) => FirVal::Choice(n.clone(), *tag, vals),
            (FirType::Record(n), _) => FirVal::Rec(n.clone(), vals),
            _ => return unsupported("constructor"),
        })
    }

    fn interp_match(&mut self, s: &FirVal, arms: &[sal_mir::fir::FirArm], env: &mut Env) -> Result<FirVal, Stop> {
        let fir = self.fir;
        for arm in arms {
            let hit = match (&arm.pattern, s) {
                (FirPattern::Wildcard, _) => true,
                (FirPattern::Int(n), FirVal::Int(v, _)) => n == v,
                (FirPattern::Bool(b), FirVal::Bool(v)) => b == v,
                (FirPattern::Variant { tag, binds, .. }, FirVal::Choice(c, t, vals)) if tag == t => {
                    let decl = fir.choices.get(c).and_then(|ch| ch.variants.iter().find(|v| v.tag == *t));
                    let decl = decl.map_or_else(|| unsupported(format!("variant {t} of {c}")), Ok)?;
                    for (field, b) in binds {
                        let i = decl.fields.iter().position(|(n, _)| n == field).map_or_else(|| unsupported(format!("payload {field}")), Ok)?;
                        env.insert(b.var, vals.get(i).cloned().map_or_else(|| unsupported("payload index"), Ok)?);
                    }
                    true
                }
                _ => false,
            };
            if hit {
                return self.eval(&arm.body, env);
            }
        }
        unsupported("no match arm")
    }

    #[allow(clippy::many_single_char_names)]
    fn interp_loop(&mut self, var: FirVar, (s, e): (FirVal, FirVal), state: &[sal_mir::fir::FirBind], init: Vec<FirVal>, body: &FirExpr, env: &mut Env) -> Result<FirVal, Stop> {
        let (FirVal::Int(s, w), FirVal::Int(e, _)) = (s, e) else { return unsupported("non-integer loop bounds") };
        let mut st = init;
        let mut i = s;
        while i < e {
            env.insert(var, FirVal::Int(i, w));
            for (b, v) in state.iter().zip(st.iter()) {
                env.insert(b.var, v.clone());
            }
            st = match (self.eval(body, env)?, state.len()) {
                (FirVal::Tuple(vs), n) if n > 1 => vs,
                (v, 1) => vec![v],
                (_, 0) => Vec::new(),
                _ => return unsupported("loop state arity"),
            };
            i += 1;
        }
        Ok(match st.len() {
            0 => FirVal::Unit,
            1 => st.remove(0),
            _ => FirVal::Tuple(st),
        })
    }
}
