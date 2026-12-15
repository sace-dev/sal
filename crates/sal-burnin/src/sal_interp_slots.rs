//! Child-handle ownership of typed container slots, mirroring the native runtime's rules R1-R8
//! (`docs/design/SAL_1_1_4_CONTAINERS.md`, section 4). A stored aggregate element (record,
//! choice, array, `Option` / `Result`) owns one `CoW` alias per `List` / `Map` / `Set` / `Queue`
//! leaf: writes retain (R1), overwrites and removals release (R2 / R3), `queuePop` moves (R4),
//! borrowed reads hand out fresh aliases as MIR does (R5), a buffer clone shares (R6), a `CoW`
//! split retains every child once (R7) and the last alias's drop releases them (R8). A bare
//! `List` / `Map` / `Set` / `Queue` element owns its one child alias too, exactly as
//! `container_layout.rs` stores it, so `List<List<T>>` retains like `List<Row>`. Every alias
//! holds one `Rc` of its buffer, so a buffer's `rc` is its `Rc::strong_count`.

use super::Heap;
use crate::sal_interp::{Eval, SalFault, Value};
use sal_core::{Item, Module, TypeExpr};
use std::collections::BTreeMap;
use std::rc::Rc;

/// The handle family of one owned child word.
#[derive(Clone, Copy)]
pub(super) enum Family {
    List,
    Map,
    Set,
    Queue,
}

/// Field types of one record (by name) or choice (per variant, positional).
enum Decl {
    Record(Vec<(String, TypeExpr)>),
    Choice(BTreeMap<String, Vec<TypeExpr>>),
}

/// Record and choice declarations with their type parameters, keyed by declaration name.
#[derive(Default)]
pub(super) struct Shapes {
    decls: BTreeMap<String, (Vec<String>, Decl)>,
}

/// A visitor of owned child words.
type Visit<'v> = &'v mut dyn FnMut(Family, &mut i64) -> Eval<()>;

impl Shapes {
    pub(super) fn new(module: &Module) -> Self {
        let mut decls = BTreeMap::new();
        for item in &module.items {
            let (name, params, decl) = match item {
                Item::Record(r) => (&r.name, &r.type_params, Decl::Record(r.fields.iter().map(|f| (f.name.clone(), f.ty.clone())).collect())),
                Item::Choice(c) => {
                    let variants = c.variants.iter().map(|v| (v.name.clone(), v.fields.iter().map(|f| f.ty.clone()).collect()));
                    (&c.name, &c.type_params, Decl::Choice(variants.collect()))
                }
                _ => continue,
            };
            decls.insert(name.clone(), (params.clone(), decl));
        }
        Self { decls }
    }

    /// `true` if a slot of type `ty` may own child handles: an aggregate or a bare container.
    fn aggregate(&self, ty: &TypeExpr) -> bool {
        match ty {
            TypeExpr::Array { .. } => true,
            TypeExpr::Generic { name, args } if name == "Secret" => args.first().is_some_and(|t| self.aggregate(t)),
            TypeExpr::Generic { name, .. } if matches!(name.as_str(), "Option" | "Result" | "List" | "Map" | "Set" | "Queue") => true,
            TypeExpr::Named(name) | TypeExpr::Generic { name, .. } => self.decls.contains_key(name),
            TypeExpr::Fn { .. } => false,
        }
    }

    // @sace-calls visit_decl
    /// Visit every owned child word of `value` (of type `ty`) in a fixed order.
    fn visit(&self, ty: &TypeExpr, value: &mut Value, depth: usize, f: Visit<'_>) -> Eval<()> {
        let family = |name: &str| match name {
            "List" => Some(Family::List),
            "Map" => Some(Family::Map),
            "Set" => Some(Family::Set),
            "Queue" => Some(Family::Queue),
            _ => None,
        };
        match (ty, value) {
            _ if depth > 64 => Ok(()),
            (TypeExpr::Generic { name, .. }, Value::Int(handle)) if *handle != 0 && family(name).is_some() => {
                family(name).map_or(Ok(()), |family| f(family, handle))
            }
            (TypeExpr::Generic { name, args }, Value::Secret(inner)) if name == "Secret" => match args.first() {
                Some(t) => self.visit(t, inner, depth + 1, f),
                None => Ok(()),
            },
            (TypeExpr::Generic { name, args }, Value::Choice(_, variant, payload)) if name == "Option" || name == "Result" => {
                let ty = match variant.as_str() {
                    "Some" | "Ok" => args.first(),
                    "Err" => args.get(1),
                    _ => None,
                };
                match (ty, payload.first_mut()) {
                    (Some(ty), Some(inner)) => self.visit(ty, inner, depth + 1, f),
                    _ => Ok(()),
                }
            }
            (TypeExpr::Array { elem, .. }, Value::List(items)) => items.iter_mut().try_for_each(|v| self.visit(elem, v, depth + 1, f)),
            (TypeExpr::Named(name), value) => self.visit_decl(name, &[], value, depth, f),
            (TypeExpr::Generic { name, args }, value) => self.visit_decl(name, args, value, depth, f),
            _ => Ok(()),
        }
    }

    // @sace-calls visit
    /// [`Shapes::visit`] of the fields of a record or choice value declared as `name<args>`.
    fn visit_decl(&self, name: &str, args: &[TypeExpr], value: &mut Value, depth: usize, f: Visit<'_>) -> Eval<()> {
        let Some((params, decl)) = self.decls.get(name) else { return Ok(()) };
        let subst: BTreeMap<String, TypeExpr> = params.iter().cloned().zip(args.iter().cloned()).collect();
        match (decl, value) {
            (Decl::Record(fields), Value::Record(_, values)) => fields.iter().try_for_each(|(field, ty)| {
                values.get_mut(field).map_or(Ok(()), |v| self.visit(&ty.substitute(&subst), v, depth + 1, f))
            }),
            (Decl::Choice(variants), Value::Choice(_, variant, payload)) => variants.get(variant.as_str()).map_or(Ok(()), |tys| {
                tys.iter().zip(payload.iter_mut()).try_for_each(|(ty, v)| self.visit(&ty.substitute(&subst), v, depth + 1, f))
            }),
            _ => Ok(()),
        }
    }
}

impl Heap {
    // @sace-calls aggregate
    /// Slot (element, map value or pool value) type of typed container `handle` when it may own
    /// child handles (an aggregate or a bare container).
    fn slot_type(&self, handle: i64) -> Option<TypeExpr> {
        self.types.get(&handle)?.last().filter(|ty| self.shapes.aggregate(ty)).cloned()
    }

    // @sace-calls family_call
    /// A fresh `CoW` alias of live child `handle`, or a stale-handle fault.
    fn alias(&mut self, family: Family, handle: i64) -> Eval<i64> {
        match self.family_call(family, "Clone", &[Value::Int(handle)]) {
            Some(Value::Int(alias)) if alias != 0 => Ok(alias),
            _ => Err(SalFault::StaleHandle),
        }
    }

    // @sace-calls slot_type
    // @sace-calls alias
    // @sace-calls visit
    /// `value`, a slot of container `handle`, with each owned child replaced by a fresh alias
    /// (R1 write, R5 borrowed read).
    pub(super) fn retain_slot(&mut self, handle: i64, mut value: Value) -> Eval {
        let Some(ty) = self.slot_type(handle) else { return Ok(value) };
        let shapes = Rc::clone(&self.shapes);
        shapes.visit(&ty, &mut value, 0, &mut |family, child| {
            *child = self.alias(family, *child)?;
            Ok(())
        })?;
        Ok(value)
    }

    // @sace-calls slot_type
    // @sace-calls release
    // @sace-calls visit
    /// Release every child that `value`, a slot of container `handle`, owns (R2 / R3).
    pub(super) fn release_slot(&mut self, handle: i64, mut value: Value) {
        let Some(ty) = self.slot_type(handle) else { return };
        let mut work = Vec::new();
        let _ = self.shapes.visit(&ty, &mut value, 0, &mut |family, child| {
            work.push((family, *child));
            Ok(())
        });
        for (family, child) in work {
            self.release(family, child);
        }
    }

    // @sace-calls slot_type
    // @sace-calls visit
    /// Drop alias `handle` (`false` if it is not live in `family`). The last alias frees the
    /// buffer and releases every child its slots own (R8), with an explicit worklist.
    pub(super) fn release(&mut self, family: Family, handle: i64) -> bool {
        let mut work = vec![(family, handle)];
        let mut live = None;
        while let Some((family, handle)) = work.pop() {
            let ty = self.slot_type(handle);
            self.types.remove(&handle);
            let slots: Option<Vec<Value>> = match family {
                Family::List => self.lists.remove(&handle).map(|rc| Rc::try_unwrap(rc).unwrap_or_default()),
                Family::Map => self.maps.remove(&handle).map(|rc| Rc::try_unwrap(rc).unwrap_or_default().into_iter().map(|(_, v)| v).collect()),
                Family::Set => self.sets.remove(&handle).map(|_| Vec::new()),
                Family::Queue => self.queues.remove(&handle).map(|rc| Rc::try_unwrap(rc).unwrap_or_default().into()),
            };
            live.get_or_insert(slots.is_some());
            let (Some(ty), Some(slots)) = (ty, slots) else { continue };
            for mut slot in slots {
                let _ = self.shapes.visit(&ty, &mut slot, 0, &mut |family, child| {
                    work.push((family, *child));
                    Ok(())
                });
            }
        }
        live.unwrap_or(false)
    }

    // @sace-calls slot_type
    // @sace-calls alias
    // @sace-calls visit
    /// Before mutating shared buffer `handle` (`rc > 1`), give it a private copy whose owned
    /// children each get their own alias (R7). Plain-element buffers are left to `Rc::make_mut`.
    pub(super) fn split(&mut self, family: Family, handle: i64) -> Eval<()> {
        let Some(ty) = self.slot_type(handle) else { return Ok(()) };
        let shapes = Rc::clone(&self.shapes);
        let retain = |heap: &mut Self, value: &mut Value| {
            shapes.visit(&ty, value, 0, &mut |family, child| {
                *child = heap.alias(family, *child)?;
                Ok(())
            })
        };
        match family {
            Family::List => {
                if let Some(mut data) = self.lists.get(&handle).filter(|rc| Rc::strong_count(rc) > 1).map(|rc| rc.to_vec()) {
                    data.iter_mut().try_for_each(|v| retain(self, v))?;
                    self.lists.insert(handle, Rc::new(data));
                }
            }
            Family::Map => {
                if let Some(mut data) = self.maps.get(&handle).filter(|rc| Rc::strong_count(rc) > 1).map(|rc| rc.to_vec()) {
                    data.iter_mut().try_for_each(|(_, v)| retain(self, v))?;
                    self.maps.insert(handle, Rc::new(data));
                }
            }
            Family::Queue => {
                if let Some(mut data) = self.queues.get(&handle).filter(|rc| Rc::strong_count(rc) > 1).map(|rc| (**rc).clone()) {
                    data.iter_mut().try_for_each(|v| retain(self, v))?;
                    self.queues.insert(handle, Rc::new(data));
                }
            }
            Family::Set => {}
        }
        Ok(())
    }
}
