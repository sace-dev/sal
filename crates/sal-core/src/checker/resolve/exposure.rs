use super::{Item, Resolver, TypeExpr, Visibility, diag};
use std::collections::BTreeSet;

impl Resolver<'_> {
    /// Private namespaced types named anywhere in a resolved type.
    fn private_types_in(&self, ty: &TypeExpr, out: &mut BTreeSet<String>) {
        let (name, args): (&String, &[TypeExpr]) = match ty {
            TypeExpr::Named(name) => (name, &[]),
            TypeExpr::Generic { name, args } => (name, args),
            TypeExpr::Array { elem, .. } | TypeExpr::Group(elem) => {
                self.private_types_in(elem, out);
                return;
            }
            TypeExpr::IntLit(_) => return,
            TypeExpr::Binary { lhs, rhs, .. } => {
                self.private_types_in(lhs, out);
                self.private_types_in(rhs, out);
                return;
            }
            TypeExpr::Fn { params, ret, .. } => return params.iter().map(|p| &p.ty).chain([ret.as_ref()]).for_each(|t| self.private_types_in(t, out)),
        };
        if let Some(scope) = self.index.types.get(name)
            && scope.visibility == Visibility::Private
            && !scope.namespace.is_empty()
        {
            out.insert(name.clone());
        }
        for arg in args {
            self.private_types_in(arg, out);
        }
    }

        /// A `public` item may not expose a `private` type in its signature, fields or variants.
    // @sace-calls private_types_in
    pub(super) fn check_exposure(&mut self, item: &Item) {
        if item.visibility() != Visibility::Public {
            return;
        }
        let mut private = BTreeSet::new();
        item.visit_signature_types(|ty| self.private_types_in(ty, &mut private));
        for ty in private {
            let owner = item.name();
            self.diags.push(diag(
                &self.symbol,
                self.span,
                format!("public `{owner}` exposes private type `{ty}`"),
                Some(format!("mark `{ty}` `public` or `{owner}` `private`")),
            ));
        }
    }
}
