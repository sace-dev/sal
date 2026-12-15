//! Bodies of the synthesized structural helpers. Every helper is pure SAL; recursion goes
//! through other helpers (so `Own` chains recurse one helper call per link), and the hash
//! word stream matches the reference interpreter bit for bit.

use super::build::{
    arm, assign, bin, boolean, call, cast, field, for_, if_, int, let_, match_stmt, named, neg, ret, var, var_,
    variant, while_,
};
use super::derive::{HelperKind, Kind};
use super::types::Variants;
use super::{Mono, MonoResult};
use sal_core::ast::{BinOp, Expr, Pattern, Stmt, TypeExpr};
use sal_core::numeric::IntWidth;

type Body = Option<MonoResult<Vec<Stmt>>>;

// @sace-calls call
fn mix(acc: Expr, word: Expr) -> Expr {
    call("sal_rt_hash_mix", vec![acc, word])
}

fn names(prefix: &str, n: usize) -> Vec<String> {
    (0..n).map(|k| format!("{prefix}{k}")).collect()
}

// @sace-calls int
fn size(n: usize) -> Expr {
    int(i128::try_from(n).unwrap_or(i128::MAX))
}

/// Byte-sequence length and byte-at builtins of a text-like kind.
fn byte_access(kind: &Kind) -> Option<(&'static str, &'static str)> {
    match kind {
        Kind::String => Some(("stringLength", "stringByteAt")),
        Kind::Bytes => Some(("bytesLength", "bytesGet")),
        Kind::StrSlice => Some(("strSliceLength", "strSliceByteAt")),
        _ => None,
    }
}

/// Lexicographic byte-wise ordering of `a` and `b`, then by length.
// @sace-calls assign
// @sace-calls bin
// @sace-calls call
// @sace-calls if_
// @sace-calls int
// @sace-calls let_
// @sace-calls neg
// @sace-calls ret
// @sace-calls var
// @sace-calls var_
// @sace-calls while_
fn bytes_cmp(len: &str, at: &str) -> Vec<Stmt> {
    let (a, b, i) = (|| var("a"), || var("b"), || var("i"));
    vec![
        let_("la", None, call(len, vec![a()])),
        let_("lb", None, call(len, vec![b()])),
        var_("i", None, int(0)),
        while_(bin(BinOp::And, bin(BinOp::Lt, i(), var("la")), bin(BinOp::Lt, i(), var("lb"))), vec![
            let_("x", None, call(at, vec![a(), i()])),
            let_("y", None, call(at, vec![b(), i()])),
            if_(bin(BinOp::Lt, var("x"), var("y")), vec![ret(neg(1))]),
            if_(bin(BinOp::Gt, var("x"), var("y")), vec![ret(int(1))]),
            assign("i", bin(BinOp::Add, i(), int(1))),
        ]),
        if_(bin(BinOp::Lt, var("la"), var("lb")), vec![ret(neg(1))]),
        if_(bin(BinOp::Gt, var("la"), var("lb")), vec![ret(int(1))]),
        ret(int(0)),
    ]
}

/// `if a < b return -1; if a > b return 1; return 0` for natively ordered operands.
// @sace-calls bin
// @sace-calls if_
// @sace-calls int
// @sace-calls neg
// @sace-calls ret
fn scalar_cmp(a: Expr, b: Expr) -> Vec<Stmt> {
    vec![
        if_(bin(BinOp::Lt, a.clone(), b.clone()), vec![ret(neg(1))]),
        if_(bin(BinOp::Gt, a, b), vec![ret(int(1))]),
        ret(int(0)),
    ]
}

impl Mono {
    /// One `case` pattern per variant of choice-like `ty`, binding `prefix0..`.
    // @sace-calls variant
    // @sace-calls variant_target
    fn variant_pat(&mut self, ty: &TypeExpr, source: &str, binds: Vec<String>) -> MonoResult<Pattern> {
        Ok(variant(&self.variant_target(ty, source)?, binds))
    }

    // @sace-calls bin
    // @sace-calls boolean
    // @sace-calls call
    // @sace-calls choice_eq
    // @sace-calls eq_expr
    // @sace-calls field
    // @sace-calls for_
    // @sace-calls if_
    // @sace-calls int
    // @sace-calls let_
    // @sace-calls ne_expr
    // @sace-calls new
    // @sace-calls ret
    // @sace-calls size
    // @sace-calls var
    pub(crate) fn eq_body(&mut self, ty: &TypeExpr, kind: Kind) -> Body {
        let (a, b) = (var("a"), var("b"));
        let run = |m: &mut Self| -> MonoResult<Vec<Stmt>> {
            Ok(match &kind {
                Kind::Record(fields) => {
                    let mut out = Vec::new();
                    for (name, fty) in fields {
                        out.push(if_(m.ne_expr(fty, field(var("a"), name), field(var("b"), name))?, vec![ret(boolean(false))]));
                    }
                    out.push(ret(boolean(true)));
                    out
                }
                Kind::Choice(variants) => vec![m.choice_eq(ty, variants)?],
                Kind::Array(elem, n) => {
                    let get = |arr: &str| call("arrayGet", vec![var(arr), var("i")]);
                    let ne = m.ne_expr(elem, get("a"), get("b"))?;
                    vec![for_("i", int(0), size(*n), vec![if_(ne, vec![ret(boolean(false))])]), ret(boolean(true))]
                }
                Kind::Own(inner) => vec![ret(m.eq_expr(inner, call("unbox", vec![a.clone()]), call("unbox", vec![b.clone()]))?)],
                Kind::Bytes => {
                    let ne = bin(BinOp::Ne, call("bytesGet", vec![var("a"), var("i")]), call("bytesGet", vec![var("b"), var("i")]));
                    vec![
                        let_("n", None, call("bytesLength", vec![var("a")])),
                        if_(bin(BinOp::Ne, var("n"), call("bytesLength", vec![var("b")])), vec![ret(boolean(false))]),
                        for_("i", int(0), var("n"), vec![if_(ne, vec![ret(boolean(false))])]),
                        ret(boolean(true)),
                    ]
                }
                Kind::Unit => vec![ret(boolean(true))],
                _ => vec![ret(m.eq_expr(ty, a.clone(), b.clone())?)],
            })
        };
        if matches!(kind, Kind::Other) { None } else { Some(run(self)) }
    }

    // @sace-calls arm
    // @sace-calls boolean
    // @sace-calls if_
    // @sace-calls match_stmt
    // @sace-calls names
    // @sace-calls ne_expr
    // @sace-calls new
    // @sace-calls ret
    // @sace-calls var
    // @sace-calls variant_pat
    fn choice_eq(&mut self, ty: &TypeExpr, variants: &Variants) -> MonoResult<Stmt> {
        let mut arms = Vec::with_capacity(variants.len());
        for (source, fields) in variants {
            let (xs, ys) = (names("x", fields.len()), names("y", fields.len()));
            let mut body = Vec::new();
            for (k, (_, fty)) in fields.iter().enumerate() {
                body.push(if_(self.ne_expr(fty, var(&xs[k]), var(&ys[k]))?, vec![ret(boolean(false))]));
            }
            body.push(ret(boolean(true)));
            let mut inner = vec![arm(self.variant_pat(ty, source, ys)?, body)];
            if variants.len() > 1 {
                inner.push(arm(Pattern::Wildcard, vec![ret(boolean(false))]));
            }
            arms.push(arm(self.variant_pat(ty, source, xs)?, vec![match_stmt(var("b"), inner)]));
        }
        Ok(match_stmt(var("a"), arms))
    }

    /// `let ck: Int32 = cmp(l, r)  if ck != 0 return ck end` for each component pair.
    // @sace-calls bin
    // @sace-calls cmp_expr
    // @sace-calls if_
    // @sace-calls int
    // @sace-calls let_
    // @sace-calls named
    // @sace-calls new
    // @sace-calls ret
    // @sace-calls var
    fn cmp_chain(&mut self, pairs: Vec<(TypeExpr, Expr, Expr)>) -> MonoResult<Vec<Stmt>> {
        let mut out = Vec::new();
        for (k, (ty, l, r)) in pairs.into_iter().enumerate() {
            let c = format!("c{k}");
            out.push(let_(&c, Some(named("Int32")), self.cmp_expr(&ty, l, r)?));
            out.push(if_(bin(BinOp::Ne, var(&c), int(0)), vec![ret(var(&c))]));
        }
        out.push(ret(int(0)));
        Ok(out)
    }

    // @sace-calls arm
    // @sace-calls bin
    // @sace-calls byte_access
    // @sace-calls bytes_cmp
    // @sace-calls call
    // @sace-calls cmp_chain
    // @sace-calls cmp_expr
    // @sace-calls field
    // @sace-calls for_
    // @sace-calls helper
    // @sace-calls if_
    // @sace-calls int
    // @sace-calls let_
    // @sace-calls match_stmt
    // @sace-calls named
    // @sace-calls names
    // @sace-calls neg
    // @sace-calls ret
    // @sace-calls scalar_cmp
    // @sace-calls size
    // @sace-calls var
    // @sace-calls variant_pat
    pub(crate) fn cmp_body(&mut self, ty: &TypeExpr, kind: Kind) -> Body {
        let (a, b) = (var("a"), var("b"));
        if let Some((len, at)) = byte_access(&kind).filter(|_| !matches!(kind, Kind::StrSlice)) {
            return Some(Ok(bytes_cmp(len, at)));
        }
        let run = |m: &mut Self| -> MonoResult<Vec<Stmt>> {
            Ok(match &kind {
                Kind::Record(fields) => {
                    let pairs = fields.iter().map(|(f, t)| (t.clone(), field(var("a"), f), field(var("b"), f))).collect();
                    m.cmp_chain(pairs)?
                }
                Kind::Choice(variants) => {
                    let tag = m.helper(HelperKind::Tag, ty)?;
                    let mut out = vec![let_("ta", None, call(&tag, vec![a.clone()])), let_("tb", None, call(&tag, vec![b.clone()]))];
                    out.extend(scalar_cmp(var("ta"), var("tb")).into_iter().take(2));
                    let mut arms = Vec::with_capacity(variants.len());
                    for (source, fields) in variants {
                        let (xs, ys) = (names("x", fields.len()), names("y", fields.len()));
                        let pairs = fields.iter().enumerate().map(|(k, (_, t))| (t.clone(), var(&xs[k]), var(&ys[k]))).collect();
                        let mut inner = vec![arm(m.variant_pat(ty, source, ys)?, m.cmp_chain(pairs)?)];
                        if variants.len() > 1 {
                            inner.push(arm(Pattern::Wildcard, vec![ret(int(0))]));
                        }
                        arms.push(arm(m.variant_pat(ty, source, xs)?, vec![match_stmt(var("b"), inner)]));
                    }
                    out.push(match_stmt(a.clone(), arms));
                    out
                }
                Kind::Array(elem, n) => {
                    let get = |arr: &str| call("arrayGet", vec![var(arr), var("i")]);
                    let c = m.cmp_expr(elem, get("a"), get("b"))?;
                    let body = vec![let_("c", Some(named("Int32")), c), if_(bin(BinOp::Ne, var("c"), int(0)), vec![ret(var("c"))])];
                    vec![for_("i", int(0), size(*n), body), ret(int(0))]
                }
                Kind::Own(inner) => vec![ret(m.cmp_expr(inner, call("unbox", vec![a.clone()]), call("unbox", vec![b.clone()]))?)],
                Kind::Bool => vec![
                    if_(bin(BinOp::Eq, a.clone(), b.clone()), vec![ret(int(0))]),
                    if_(a.clone(), vec![ret(int(1))]),
                    ret(neg(1)),
                ],
                Kind::Unit => vec![ret(int(0))],
                _ => scalar_cmp(a.clone(), b.clone()),
            })
        };
        if matches!(kind, Kind::Other | Kind::Id | Kind::StrSlice) { None } else { Some(run(self)) }
    }

    /// `var h = acc` then one `h = __sal_hash_<T>(h, component)` per component.
    // @sace-calls assign
    // @sace-calls hash_expr
    // @sace-calls named
    // @sace-calls ret
    // @sace-calls var
    // @sace-calls var_
    fn hash_fold(&mut self, start: Expr, parts: Vec<(TypeExpr, Expr)>) -> MonoResult<Vec<Stmt>> {
        let mut out = vec![var_("h", Some(named("UInt64")), start)];
        for (ty, x) in parts {
            out.push(assign("h", self.hash_expr(&ty, var("h"), x)?));
        }
        out.push(ret(var("h")));
        Ok(out)
    }

    // @sace-calls arm
    // @sace-calls assign
    // @sace-calls byte_access
    // @sace-calls call
    // @sace-calls cast
    // @sace-calls field
    // @sace-calls for_
    // @sace-calls hash_expr
    // @sace-calls hash_fold
    // @sace-calls hash_scalar
    // @sace-calls hash_wide
    // @sace-calls int
    // @sace-calls let_
    // @sace-calls match_stmt
    // @sace-calls mix
    // @sace-calls named
    // @sace-calls names
    // @sace-calls ret
    // @sace-calls size
    // @sace-calls var
    // @sace-calls var_
    // @sace-calls variant_pat
    pub(crate) fn hash_body(&mut self, ty: &TypeExpr, kind: Kind) -> Body {
        let (acc, x) = (var("acc"), var("x"));
        if let Some((len, at)) = byte_access(&kind) {
            let byte = call(at, vec![var("x"), var("i")]);
            let word = if matches!(kind, Kind::Bytes) { cast(byte, named("Int")) } else { byte };
            return Some(Ok(vec![
                let_("n", None, call(len, vec![x])),
                var_("h", Some(named("UInt64")), mix(acc, var("n"))),
                for_("i", int(0), var("n"), vec![assign("h", mix(var("h"), word))]),
                ret(var("h")),
            ]));
        }
        let run = |m: &mut Self| -> MonoResult<Vec<Stmt>> {
            Ok(match &kind {
                Kind::Record(fields) => {
                    let parts = fields.iter().map(|(f, t)| (t.clone(), field(var("x"), f))).collect();
                    m.hash_fold(acc.clone(), parts)?
                }
                Kind::Choice(variants) => {
                    let mut arms = Vec::with_capacity(variants.len());
                    for (tag, (source, fields)) in variants.iter().enumerate() {
                        let xs = names("x", fields.len());
                        let parts = fields.iter().enumerate().map(|(k, (_, t))| (t.clone(), var(&xs[k]))).collect();
                        let start = mix(acc.clone(), size(tag));
                        arms.push(arm(m.variant_pat(ty, source, xs)?, m.hash_fold(start, parts)?));
                    }
                    vec![match_stmt(x.clone(), arms)]
                }
                Kind::Array(elem, n) => {
                    let step = m.hash_expr(elem, var("h"), call("arrayGet", vec![var("x"), var("i")]))?;
                    vec![var_("h", Some(named("UInt64")), acc.clone()), for_("i", int(0), size(*n), vec![assign("h", step)]), ret(var("h"))]
                }
                Kind::Own(inner) => vec![ret(m.hash_expr(inner, acc.clone(), call("unbox", vec![x.clone()]))?)],
                Kind::UnitOf(base) => vec![ret(m.hash_expr(base, acc.clone(), cast(x.clone(), base.clone()))?)],
                Kind::Unit => vec![ret(acc.clone())],
                Kind::Decimal => {
                    // One runtime call normalizes the full `i128` mantissa (no `Int` overflow).
                    m.uses_dec_hash = true;
                    vec![ret(call("sal_rt_dec_hash", vec![acc.clone(), x.clone()]))]
                }
                Kind::Int(w @ (IntWidth::Int128 | IntWidth::UInt128)) => m.hash_wide(*w == IntWidth::Int128)?,
                _ => Self::hash_scalar(&kind),
            })
        };
        if matches!(kind, Kind::Other | Kind::Id | Kind::Float) { None } else { Some(run(self)) }
    }

    /// `Int128` / `UInt128` without a trapping cast: a value inside the `Int64` / `UInt64`
    /// range keeps its single word (the reference interpreter's stream); any other value
    /// folds its high then its low 64-bit word, each masked into `UInt64` range first.
    // @sace-calls bin
    // @sace-calls cast
    // @sace-calls hash_expr
    // @sace-calls if_
    // @sace-calls int
    // @sace-calls mix
    // @sace-calls named
    // @sace-calls neg
    // @sace-calls ret
    // @sace-calls var
    fn hash_wide(&mut self, signed: bool) -> MonoResult<Vec<Stmt>> {
        let (acc, x, u64_ty) = (var("acc"), var("x"), named("UInt64"));
        let mask = || int(i128::from(u64::MAX));
        let word = |e: Expr| cast(bin(BinOp::BitAnd, e, mask()), named("UInt64"));
        let in_word = bin(BinOp::And, bin(BinOp::Ge, x.clone(), int(0)), bin(BinOp::Le, x.clone(), mask()));
        let mut out = vec![if_(in_word, vec![ret(self.hash_expr(&u64_ty, acc.clone(), cast(x.clone(), u64_ty.clone()))?)])];
        if signed {
            let negative_word = bin(BinOp::And, bin(BinOp::Lt, x.clone(), int(0)), bin(BinOp::Ge, x.clone(), neg(9_223_372_036_854_775_808)));
            out.push(if_(negative_word, vec![ret(mix(acc.clone(), cast(x.clone(), named("Int"))))]));
        }
        let high = self.hash_expr(&u64_ty, acc, word(bin(BinOp::Shr, x.clone(), int(64))))?;
        out.push(ret(self.hash_expr(&u64_ty, high, word(x))?));
        Ok(out)
    }

    /// Word streams of integers (unsigned zero-extended, `UInt64` bit-cast) and `Bool` (a
    /// `Decimal` is one `sal_rt_dec_hash` call, see `hash_body`).
    // @sace-calls bin
    // @sace-calls cast
    // @sace-calls if_
    // @sace-calls int
    // @sace-calls mix
    // @sace-calls named
    // @sace-calls ret
    // @sace-calls var
    fn hash_scalar(kind: &Kind) -> Vec<Stmt> {
        let (acc, x) = (var("acc"), var("x"));
        let int_ty = || named("Int");
        match kind {
            Kind::Int(IntWidth::UInt64) => {
                let big = || Expr::IntLit(9_223_372_036_854_775_807, sal_core::Span::default());
                let wrapped = bin(BinOp::Sub, bin(BinOp::Sub, cast(bin(BinOp::Sub, x.clone(), Expr::IntLit(9_223_372_036_854_775_808, sal_core::Span::default())), int_ty()), big()), int(1));
                vec![if_(bin(BinOp::Gt, x.clone(), big()), vec![ret(mix(acc.clone(), wrapped))]), ret(mix(acc, cast(x, int_ty())))]
            }
            Kind::Int(IntWidth::Int64) => vec![ret(mix(acc, x))],
            Kind::Bool => vec![if_(x, vec![ret(mix(acc.clone(), int(1)))]), ret(mix(acc, int(0)))],
            _ => vec![ret(mix(acc, cast(x, int_ty())))],
        }
    }

    // @sace-calls arm
    // @sace-calls match_stmt
    // @sace-calls ret
    // @sace-calls size
    // @sace-calls var
    // @sace-calls variant_pat
    pub(crate) fn tag_body(&mut self, ty: &TypeExpr, kind: Kind) -> Body {
        let Kind::Choice(variants) = kind else {
            return None;
        };
        let run = |m: &mut Self| -> MonoResult<Vec<Stmt>> {
            let mut arms = Vec::with_capacity(variants.len());
            for (tag, (source, fields)) in variants.iter().enumerate() {
                let binds = vec!["_".to_string(); fields.len()];
                arms.push(arm(m.variant_pat(ty, source, binds)?, vec![ret(size(tag))]));
            }
            Ok(vec![match_stmt(var("x"), arms)])
        };
        Some(run(self))
    }
}
