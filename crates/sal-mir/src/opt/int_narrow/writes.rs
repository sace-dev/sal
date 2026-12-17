//! Every write to a narrowing key, gathered in one walk per function body.
//!
//! A local is written by its `let` initializers, by `assign`s to the bare local and (a `for`
//! variable) by its range; a record field by every record literal and every `assign` whose
//! place path ends in it. An `edit` argument hands the callee the address of its place: a bare
//! local or an integer field passed that way escapes, and is never narrowed (a whole record
//! passed by address is fine, the callee's own field `assign`s are writes like any other).

use super::decls::{Decls, Key, Poison, Src, place_field};
use super::facts::requires_prefix;
use crate::mir::refs::expr_children;
use crate::mir::{MirArg, MirExpr, MirExprKind, MirPlace, MirStmt};

/// One function body's walk state.
struct WriteWalk<'a, 'm> {
    fi: usize,
    out: &'a mut Decls<'m>,
    poison: &'a mut Poison,
}

impl<'m> WriteWalk<'_, 'm> {
    // @sace-calls place_field
    /// The key `place` names in this function (`None`: none, or unresolved and poisoned).
    fn place_key(&mut self, place: &MirPlace) -> Option<Key> {
        if place.fields.is_empty() {
            return Some(Key::Local(self.fi, place.local.clone()));
        }
        let types = self.out.local_types.get(self.fi)?;
        match place_field(place, types, &self.out.rec_fields) {
            Ok(Some((r, f))) => Some(Key::Field(r, f)),
            Ok(None) => None,
            Err(name) => {
                self.poison.field_names.insert(name);
                None
            }
        }
    }

    // @sace-calls place_key
    fn expr(&mut self, e: &'m MirExpr) {
        match &e.kind {
            MirExprKind::Record { name, fields } => {
                for (f, v) in fields {
                    self.out.writes.push((Key::Field(name.clone(), f.clone()), Src::Expr(self.fi, v)));
                }
            }
            MirExprKind::Call { args, .. } => {
                for a in args {
                    if let MirArg::Place(p) = a
                        && let Some(k) = self.place_key(p)
                    {
                        self.out.assigned.insert(k.clone());
                        self.poison.keys.insert(k);
                    }
                }
            }
            _ => {}
        }
        for c in expr_children(e) {
            self.expr(c);
        }
    }

    // @sace-calls expr
    // @sace-calls place_key
    fn stmts(&mut self, body: &'m [MirStmt]) {
        for stmt in body {
            match stmt {
                MirStmt::Let { name, value, .. } => {
                    self.out.writes.push((Key::Local(self.fi, name.clone()), Src::Expr(self.fi, value)));
                }
                MirStmt::Assign { place, value } => {
                    if let Some(k) = self.place_key(place) {
                        self.out.assigned.insert(k.clone());
                        self.out.writes.push((k, Src::Expr(self.fi, value)));
                    }
                }
                MirStmt::ForRange { var, start, end, body, .. } => {
                    let head = !crate::mir::for_head(body).0.is_empty();
                    self.out.writes.push((Key::Local(self.fi, var.clone()), Src::Range(self.fi, start, end, head)));
                }
                _ => {}
            }
            let (exprs, bodies) = crate::mir::refs::stmt_parts(stmt);
            for e in exprs {
                self.expr(e);
            }
            for b in bodies {
                self.stmts(b);
            }
        }
    }
}

// @sace-calls stmts
// @sace-calls requires_prefix
/// Appends every write of function number `fi` (`body`) to `out.writes`, and every escaping
/// key to `poison`. A key written in the leading `requires` prefix is poisoned too: that write
/// runs before the later `requires` bounding the parameters held.
pub(super) fn collect_writes<'m>(fi: usize, body: &'m [MirStmt], out: &mut Decls<'m>, poison: &mut Poison) {
    let (head, rest) = body.split_at_checked(requires_prefix(body)).unwrap_or((&[], body));
    let first = out.writes.len();
    let mut walk = WriteWalk { fi, out, poison };
    walk.stmts(head);
    let early: Vec<Key> = walk.out.writes.iter().skip(first).map(|(k, _)| k.clone()).collect();
    walk.poison.keys.extend(early);
    walk.stmts(rest);
}

#[cfg(test)]
mod writes_tests {
    use super::super::decls::{Key, Src, collect};
    use crate::mir::lower_module_to_mir;

    const SRC: &str = "record Acc\n  n: Int\n  tag: Int\nend\n\nfunction bump(edit k: Int) returns Unit\n  k = k + 1\nend\n\nfunction f(n: Int) returns Int\n  var a = Acc(n: 0, tag: 3)\n  var c = 0\n  var e = 1\n  for i in 0..10\n    a.n = i\n    c = c + 1\n  end\n  bump(edit e)\n  return a.n + a.tag + c + e\nend\n";

    #[test]
    fn writes_cover_lets_assigns_ranges_literals_and_poison_escapes() -> Result<(), String> {
        let module = sal_core::parse_module(SRC).map_err(|e| e.to_string())?;
        sal_core::check_module(&module).map_err(|e| e.to_string())?;
        let mir = lower_module_to_mir(&module, Some(&["f"])).map_err(|e| e.to_string())?;
        let fi = mir.functions.iter().position(|f| f.name == "f").ok_or("no f")?;
        let d = collect(&mir);
        let count = |k: &Key| d.writes.iter().filter(|(w, _)| w == k).count();
        let local = |n: &str| Key::Local(fi, n.to_string());
        let field = |n: &str| Key::Field("Acc".to_string(), n.to_string());
        // `f` is exported but `Acc` is internal to it, so both fields stay narrowable.
        assert_eq!((count(&field("n")), count(&field("tag"))), (2, 1));
        assert_eq!((count(&local("c")), count(&local("i"))), (2, 1));
        assert!(d.writes.iter().any(|(k, s)| k == &local("i") && matches!(s, Src::Range(..))));
        assert!(!d.widths.contains_key(&local("e")), "an `edit` argument escapes");
        assert!(!d.widths.contains_key(&local("n")), "parameters are never narrowed");
        assert!(!d.widths.keys().any(|k| matches!(k, Key::Local(i, _) if *i != fi && mir.functions[*i].name == "bump")));
        Ok(())
    }
}
