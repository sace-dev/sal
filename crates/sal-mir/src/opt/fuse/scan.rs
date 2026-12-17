//! Fail-closed legality scan of certified pure loop fusion: finds the first fusable pair of
//! adjacent `ForRange` loops of one `effects none` function (see [`super`] for the rules) and
//! describes the rewrite as a [`FusePlan`], without touching the function.

use crate::elide::ProvedNodes;
use crate::mir::refs::{expr_children, stmt_parts};
use crate::mir::{MirArg, MirExpr, MirExprKind, MirFunction, MirPattern, MirStmt, MirType, SiteNode, obligation_site_nodes};
use std::collections::BTreeSet;

/// One fusion: where the loops are and what the rewrite deletes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct FusePlan {
    /// `(statement index, nested body index)` steps from the function body to the list.
    pub path: Vec<(usize, usize)>,
    /// Index of the intermediate array's `Let` in that list.
    pub arr_let: usize,
    /// Indices of the producer and consumer loops (`first + 1..second` are hoisted `Let`s).
    pub first: usize,
    pub second: usize,
    /// The intermediate array, its element type, and the producer's `ArraySet` position.
    pub arr: String,
    pub elem: MirType,
    pub set_pos: usize,
    /// Loop variables of the producer and the consumer.
    pub v1: String,
    pub v2: String,
    /// Certified site nodes the rewrite deletes (the `ArraySet` and every `ArrayGet` check).
    pub dropped: BTreeSet<SiteNode>,
}

/// What the scan of one loop body collected.
#[derive(Debug, Default)]
struct BodyScan {
    /// Every local the body mentions (read, written or declared).
    names: BTreeSet<String>,
    /// Every local the body writes or declares.
    writes: BTreeSet<String>,
    /// `ArrayGet(arr, idx)` nodes of the scanned array at exactly the loop index.
    gets: Vec<SiteNode>,
    /// A construct fusion never moves was found.
    blocked: bool,
}

/// Scan context: the intermediate array, the loop index it must be read at, total callees.
struct Cx<'a> {
    arr: &'a str,
    idx: &'a str,
    total: &'a dyn Fn(&str) -> bool,
}

const fn site_node(addr: usize, stmt: bool) -> SiteNode {
    SiteNode { addr, stmt }
}

const fn fuse_scalar(ty: &MirType) -> bool {
    matches!(ty, MirType::Int(_) | MirType::Float32 | MirType::Float64 | MirType::Bool)
}

const fn literal(e: &MirExpr) -> bool {
    matches!(e.kind, MirExprKind::Int(_) | MirExprKind::Float(_) | MirExprKind::Bool(_) | MirExprKind::Zero)
}

// @sace-calls literal
// @sace-calls fuse_scalar
/// A side-effect-free `Let` of a scalar literal fusion may hoist above the producer loop.
fn hoistable(s: &MirStmt) -> bool {
    matches!(s, MirStmt::Let { ty, value, .. } if fuse_scalar(ty) && literal(value))
}

/// A loop bound fusion may share: an integer literal or a local (checked unwritten later).
const fn simple_bound(e: &MirExpr) -> bool {
    matches!(e.kind, MirExprKind::Int(_) | MirExprKind::Local(_))
}

// @sace-calls scan_list
// @sace-calls obligation_site_nodes
/// The first fusable loop pair of `f` (`None`: nothing is legal to fuse). `proved` are the
/// certified nodes of `f`; `total(callee)` tells whether a callee is proved total.
pub(super) fn plan_fusion(f: &MirFunction, proved: &ProvedNodes, total: &dyn Fn(&str) -> bool) -> Option<FusePlan> {
    if !f.pure || proved.is_empty() {
        return None;
    }
    let sites = obligation_site_nodes(f, &|_| 0);
    let certified = |loops: &BTreeSet<SiteNode>| sites.iter().filter(|(_, n)| loops.contains(n)).all(|(s, n)| proved.contains_key(&(*n, s.kind)));
    let mut path = Vec::new();
    scan_list(f, &f.body, &mut path, &certified, total)
}

// @sace-calls try_pair
// @sace-calls hoistable
/// [`plan_fusion`] over one statement list, then its nested bodies in pre-order.
fn scan_list(f: &MirFunction, list: &[MirStmt], path: &mut Vec<(usize, usize)>, certified: &dyn Fn(&BTreeSet<SiteNode>) -> bool, total: &dyn Fn(&str) -> bool) -> Option<FusePlan> {
    for (j, stmt) in list.iter().enumerate() {
        if !matches!(stmt, MirStmt::ForRange { .. }) {
            continue;
        }
        let k = j + 1 + list[j + 1..].iter().take_while(|s| hoistable(s)).count();
        if let Some(plan) = list.get(k).and_then(|_| try_pair(f, list, j, k, certified, total)) {
            return Some(FusePlan { path: path.clone(), ..plan });
        }
    }
    for (i, stmt) in list.iter().enumerate() {
        for (b, body) in stmt_parts(stmt).1.into_iter().enumerate() {
            path.push((i, b));
            let found = scan_list(f, body, path, certified, total);
            path.pop();
            if found.is_some() {
                return found;
            }
        }
    }
    None
}

// @sace-calls literal_array
// @sace-calls scan_stmts
// @sace-calls simple_bound
// @sace-calls count_mentions
// @sace-calls collect_nodes
// @sace-calls producer_set
// @sace-calls for_head
/// The plan fusing `list[j]` (producer) into `list[k]` (consumer), when every rule holds.
fn try_pair(f: &MirFunction, list: &[MirStmt], j: usize, k: usize, certified: &dyn Fn(&BTreeSet<SiteNode>) -> bool, total: &dyn Fn(&str) -> bool) -> Option<FusePlan> {
    let MirStmt::ForRange { var: v1, ty: t1, start: s1, end: e1, body: b1 } = &list[j] else { return None };
    let MirStmt::ForRange { var: v2, ty: t2, start: s2, end: e2, body: b2 } = &list[k] else { return None };
    if t1 != t2 || s1 != s2 || e1 != e2 || !simple_bound(s1) || !simple_bound(e1) {
        return None;
    }
    // `for_head` splits by `rposition("$spec.invariant")`: fusing a loop carrying an invariant
    // prefix would pull the entire producer body ahead of the `i < hi` exit check.
    if !crate::mir::for_head(b1).0.is_empty() || !crate::mir::for_head(b2).0.is_empty() {
        return None;
    }
    let (set_pos, arr, elem, set_node) = producer_set(b1, v1)?;
    let arr_let = list[..j].iter().position(|s| matches!(s, MirStmt::Let { name, value, .. } if *name == arr && literal_array(value)))?;
    let (mut p1, mut p2) = (BodyScan::default(), BodyScan::default());
    p1.scan_stmts(b1, &Cx { arr: &arr, idx: v1, total });
    p2.scan_stmts(b2, &Cx { arr: &arr, idx: v2, total });
    for p in [&mut p1, &mut p2] {
        p.names.remove(&arr);
        p.writes.remove(&arr);
    }
    let hoisted: BTreeSet<&str> = list[j + 1..k].iter().filter_map(|s| if let MirStmt::Let { name, .. } = s { Some(name.as_str()) } else { None }).collect();
    let bound_ok = |e: &MirExpr| !matches!(&e.kind, MirExprKind::Local(n) if p1.writes.contains(n) || hoisted.contains(n.as_str()));
    let independent = p1.writes.is_disjoint(&p2.names)
        && p2.writes.is_disjoint(&p1.names)
        && !p1.writes.contains(v1)
        && !p2.writes.contains(v2)
        && (v1 == v2 || (!p2.names.contains(v1) && !p1.names.contains(v2)))
        && hoisted.iter().all(|h| !p1.names.contains(*h));
    // Every mention of `arr` in the whole function: its `Let`, the producer's set, the gets.
    let exact = !p2.gets.is_empty() && count_mentions(&f.body, &arr) == 2 + p2.gets.len();
    if p1.blocked || p2.blocked || !independent || !bound_ok(s1) || !bound_ok(e1) || !exact {
        return None;
    }
    let mut loops = BTreeSet::new();
    collect_nodes(&list[j], &mut loops);
    collect_nodes(&list[k], &mut loops);
    if !certified(&loops) {
        return None;
    }
    let mut dropped: BTreeSet<SiteNode> = p2.gets.iter().copied().collect();
    dropped.insert(set_node);
    Some(FusePlan { path: Vec::new(), arr_let, first: j, second: k, arr, elem, set_pos, v1: v1.clone(), v2: v2.clone(), dropped })
}

// @sace-calls site_node
// @sace-calls fuse_scalar
/// The producer's single top-level `arraySet(edit arr, v1, value)` into a whole local array
/// of plain scalars: `(position, array, element type, statement node)`.
fn producer_set(body: &[MirStmt], v1: &str) -> Option<(usize, String, MirType, SiteNode)> {
    body.iter().enumerate().find_map(|(i, s)| match s {
        MirStmt::ArraySet { place, index, .. } if place.fields.is_empty() && matches!(&index.kind, MirExprKind::Local(n) if n == v1) => match &place.ty {
            MirType::Array(elem, _) if fuse_scalar(elem) => Some((i, place.local.clone(), (**elem).clone(), site_node(std::ptr::from_ref(s).addr(), true))),
            _ => None,
        },
        _ => None,
    })
}

// @sace-calls literal
/// An array initializer fusion may delete: all zero bits or a literal of scalar literals.
fn literal_array(e: &MirExpr) -> bool {
    match &e.kind {
        MirExprKind::Zero => true,
        MirExprKind::ArrayLit(items) => items.iter().all(literal),
        _ => false,
    }
}

// @sace-calls site_node
// @sace-calls stmt_parts
// @sace-calls expr_children
/// Every node (statements and expressions) of `stmt`, keyed as [`SiteNode`]s.
fn collect_nodes(stmt: &MirStmt, out: &mut BTreeSet<SiteNode>) {
    fn expr(e: &MirExpr, out: &mut BTreeSet<SiteNode>) {
        out.insert(site_node(std::ptr::from_ref(e).addr(), false));
        for c in expr_children(e) {
            expr(c, out);
        }
    }
    out.insert(site_node(std::ptr::from_ref(stmt).addr(), true));
    let (exprs, bodies) = stmt_parts(stmt);
    for e in exprs {
        expr(e, out);
    }
    for s in bodies.into_iter().flatten() {
        collect_nodes(s, out);
    }
}

// @sace-calls stmt_parts
// @sace-calls expr_children
/// How many times `body` names local `name` (declarations, places and reads).
fn count_mentions(body: &[MirStmt], name: &str) -> usize {
    fn expr(e: &MirExpr, name: &str) -> usize {
        let own = match &e.kind {
            MirExprKind::Local(n) => usize::from(n == name),
            MirExprKind::Call { args, .. } => args.iter().filter(|a| matches!(a, MirArg::Place(p) if p.local == name)).count(),
            _ => 0,
        };
        own + expr_children(e).into_iter().map(|c| expr(c, name)).sum::<usize>()
    }
    body.iter()
        .map(|s| {
            let own = match s {
                MirStmt::Let { name: n, .. } | MirStmt::ForRange { var: n, .. } => usize::from(n == name),
                MirStmt::Assign { place, .. } | MirStmt::ArraySet { place, .. } | MirStmt::Drop(place) => usize::from(place.local == name),
                MirStmt::Match { arms, .. } => arms.iter().filter(|a| matches!(&a.pattern, MirPattern::Variant { bindings, .. } if bindings.iter().any(|b| b.local == name))).count(),
                _ => 0,
            };
            let (exprs, bodies) = stmt_parts(s);
            own + exprs.into_iter().map(|e| expr(e, name)).sum::<usize>() + bodies.into_iter().map(|b| count_mentions(b, name)).sum::<usize>()
        })
        .sum()
}

impl BodyScan {
    fn note_write(&mut self, name: &str) {
        self.names.insert(name.to_owned());
        self.writes.insert(name.to_owned());
    }

    // @sace-calls note_write
    // @sace-calls scan_expr
        // @sace-calls note_write
    // @sace-calls scan_expr
    /// Collects names and blocks every construct fusion never moves: `while`, `break`,
    /// `continue`, `return`, `Drop`, and `Slice` writes.
    fn scan_stmts(&mut self, stmts: &[MirStmt], cx: &Cx<'_>) {
        for s in stmts {
            match s {
                MirStmt::Let { name, .. } | MirStmt::ForRange { var: name, .. } => self.note_write(name),
                MirStmt::Assign { place, .. } => self.note_write(&place.local),
                MirStmt::ArraySet { place, .. } => {
                    self.note_write(&place.local);
                    if matches!(place.ty, MirType::Slice(_)) {
                        self.blocked = true;
                    }
                }
                MirStmt::Match { arms, .. } => {
                    for a in arms {
                        if let MirPattern::Variant { bindings, .. } = &a.pattern {
                            for b in bindings {
                                self.note_write(&b.local);
                            }
                        }
                    }
                }
                MirStmt::While { .. } | MirStmt::Break | MirStmt::Continue | MirStmt::Return(_) | MirStmt::Drop(_) => self.blocked = true,
                MirStmt::If { .. } | MirStmt::TrapIf { .. } | MirStmt::Expr(_) => {}
            }
            let (exprs, bodies) = stmt_parts(s);
            for e in exprs {
                self.scan_expr(e, cx);
            }
            for b in bodies {
                self.scan_stmts(b, cx);
            }
        }
    }

    // @sace-calls site_node
    // @sace-calls note_write
        // @sace-calls site_node
    // @sace-calls note_write
    /// Reads, `edit` places and blockers of one expression: runtime builtins, views, heap-box
    /// / decimal ops, any `Slice` / `StrSlice` value (it may alias an array) and calls of
    /// non-total callees.
    fn scan_expr(&mut self, e: &MirExpr, cx: &Cx<'_>) {
        match &e.kind {
            MirExprKind::Local(n) => {
                self.names.insert(n.clone());
            }
            MirExprKind::ArrayGet { array, index } => {
                let at = |x: &MirExpr, want: &str| matches!(&x.kind, MirExprKind::Local(n) if n == want);
                if at(array, cx.arr) && at(index, cx.idx) {
                    self.gets.push(site_node(std::ptr::from_ref(e).addr(), false));
                }
            }
            MirExprKind::Call { callee, args } => {
                self.blocked |= !(cx.total)(callee);
                for a in args {
                    if let MirArg::Place(p) = a {
                        self.note_write(&p.local);
                    }
                }
            }
            MirExprKind::Runtime { .. }
            | MirExprKind::View { .. }
            | MirExprKind::DecLit(_)
            | MirExprKind::OwnNew(_)
            | MirExprKind::Unbox { .. }
            | MirExprKind::DeepClone(_) => self.blocked = true,
            _ => {}
        }
        self.blocked |= matches!(e.ty, MirType::Slice(_) | MirType::StrSlice);
        for c in expr_children(e) {
            self.scan_expr(c, cx);
        }
    }
}
