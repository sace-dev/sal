use std::collections::BTreeMap;
use std::sync::Arc;
use sal_core::ast::Param;
use sal_core::{Stmt, TypeExpr};
use super::EvalValue;
use super::heap::Heap;

#[derive(Clone, PartialEq)]
pub(super) enum Value {
    Unit,
    Bool(bool),
    Int(i64),
    Int8(i8),
    Int16(i16),
    Int32(i32),
    UInt8(u8),
    UInt16(u16),
    UInt32(u32),
    UInt64(u64),
    Int128(i128),
    UInt128(u128),
    Float32(f32),
    Float64(f64),
    Decimal(i128, u8),
    String(String),
    BytesHandle(i64),
    Secret(Box<Self>),
    List(Vec<Self>),
    Map(BTreeMap<String, Self>),
    Record(String, BTreeMap<String, Self>),
    Choice(String, String, Vec<Self>),
    PoolHandle {
        pool_id: u64,
        slot: usize,
        r#gen: u64,
    },
    /// `Own<T>`: a uniquely owned box; transparent to equality, ordering and hashing.
    Own(OwnBox),
    /// `StrSlice`: a borrowed byte view of a `String` (the checker keeps it non-escaping).
    StrSlice(Vec<u8>),
    /// A closure value; copying it deep-copies its captured environment.
    Closure(Box<Closure>),
}

/// A closure: captured values, shared code, and single-use state. `Clone` deep-copies the
/// environment (mutable value semantics); the code is immutable and shared, and so is the
/// single-use id, so every copy of a `FnOnce` closure shares its one call.
#[derive(Clone)]
pub(super) struct Closure {
    /// Captured outer values by name.
    pub(super) env: BTreeMap<String, Value>,
    /// Outer names captured by `edit` (assigned, or passed as `edit`, inside the body).
    pub(super) edits: Vec<String>,
    pub(super) code: Arc<ClosureCode>,
    /// Single-use (`FnOnce`) id: calling any copy records it in the interpreter's spent set,
    /// and a second call traps.
    pub(super) once_id: Option<u64>,
    /// Unique (never reused) id of the frame activation that created a non-escaping closure:
    /// calls made from that frame (or through call arguments and captures) write its `edit`
    /// captures back to the frame. Cleared when the closure escapes through a return.
    pub(super) origin: Option<u64>,
}

/// Closures compare by captured state and code. `origin` and `once_id` are interpreter
/// bookkeeping, never part of a closure's value, so they cannot make equality depend on
/// which activation or allocation produced a closure.
impl PartialEq for Closure {
    fn eq(&self, other: &Self) -> bool {
        self.env == other.env
            && self.edits == other.edits
            && self.code == other.code
            && self.once_id.is_some() == other.once_id.is_some()
    }
}

/// The code of a closure, with the generic instantiation and static types it was created in.
#[derive(PartialEq)]
pub(super) struct ClosureCode {
    pub(super) params: Vec<Param>,
    pub(super) body: Vec<Stmt>,
    pub(super) ret: TypeExpr,
    pub(super) subst: BTreeMap<String, TypeExpr>,
    pub(super) types: BTreeMap<String, TypeExpr>,
}

static UNIT: Value = Value::Unit;

/// Unique box behind `Own<T>`. Cloning is a deep copy and dropping frees every node; both
/// walk a long `Own` chain iteratively, so a list of any length cannot overflow the host stack.
#[derive(PartialEq)]
pub(super) struct OwnBox(Option<Box<Value>>);

impl Clone for OwnBox {
    // @sace-calls get
    // @sace-calls copy_unlinked
    // @sace-calls fill_links
    fn clone(&self) -> Self {
        // Pass 1 (breadth-first): copy each node with its `Own` links left empty; the nodes
        // it links to get the next indices, so every child index exceeds its parent's.
        let mut sources: Vec<&Value> = vec![self.get()];
        let mut nodes: Vec<(Option<Value>, std::ops::Range<usize>)> = Vec::new();
        while let Some(source) = sources.get(nodes.len()).copied() {
            let mut links = Vec::new();
            let copy = copy_unlinked(source, &mut links);
            let first = sources.len();
            sources.extend(links);
            nodes.push((Some(copy), first..sources.len()));
        }
        // Pass 2: fill links from the last node back, so children are complete first.
        for index in (0..nodes.len()).rev() {
            let Some((copy, children)) = nodes.get_mut(index).map(|(c, r)| (c.take(), r.clone())) else {
                continue;
            };
            let mut built: Vec<Value> = Vec::with_capacity(children.len());
            for child in children {
                built.extend(nodes.get_mut(child).and_then(|(c, _)| c.take()));
            }
            if let Some((slot, _)) = nodes.get_mut(index) {
                *slot = copy.map(|mut copy| {
                    fill_links(&mut copy, &mut built.into_iter());
                    copy
                });
            }
        }
        Self(nodes.into_iter().next().and_then(|(root, _)| root).map(Box::new))
    }
}

/// A copy of `value` whose `Own` links are empty; the linked values are queued in `links`
/// in traversal order.
// @sace-calls get
// @sace-calls copy_fields
fn copy_unlinked<'v>(value: &'v Value, links: &mut Vec<&'v Value>) -> Value {
    let mut copy_all = |items: &'v [Value]| items.iter().map(|item| copy_unlinked(item, links)).collect();
    match value {
        Value::Own(own) => {
            links.push(own.get());
            Value::Own(OwnBox(None))
        }
        Value::Secret(inner) => Value::Secret(Box::new(copy_unlinked(inner, links))),
        Value::List(items) => Value::List(copy_all(items)),
        Value::Choice(name, variant, items) => Value::Choice(name.clone(), variant.clone(), copy_all(items)),
        Value::Map(fields) => Value::Map(copy_fields(fields, links)),
        Value::Record(name, fields) => Value::Record(name.clone(), copy_fields(fields, links)),
        other => other.clone(),
    }
}

fn copy_fields<'v>(fields: &'v BTreeMap<String, Value>, links: &mut Vec<&'v Value>) -> BTreeMap<String, Value> {
    fields.iter().map(|(key, item)| (key.clone(), copy_unlinked(item, links))).collect()
}

/// Refill the empty `Own` links of a `copy_unlinked` copy, in the same traversal order.
fn fill_links(value: &mut Value, children: &mut impl Iterator<Item = Value>) {
    match value {
        Value::Own(own) => own.0 = children.next().map(Box::new),
        Value::Secret(inner) => fill_links(inner, children),
        Value::List(items) | Value::Choice(_, _, items) => {
            items.iter_mut().for_each(|item| fill_links(item, children));
        }
        Value::Map(fields) | Value::Record(_, fields) => {
            fields.values_mut().for_each(|item| fill_links(item, children));
        }
        _ => {}
    }
}

impl OwnBox {
    pub(super) fn new(value: Value) -> Self {
        Self(Some(Box::new(value)))
    }

    pub(super) fn get(&self) -> &Value {
        self.0.as_deref().unwrap_or(&UNIT)
    }

    pub(super) fn get_mut(&mut self) -> Option<&mut Value> {
        self.0.as_deref_mut()
    }

    pub(super) fn into_inner(mut self) -> Value {
        self.0.take().map_or(Value::Unit, |inner| *inner)
    }
}

impl Drop for OwnBox {
    // @sace-calls detach_owns
    fn drop(&mut self) {
        let mut pending: Vec<Value> = self.0.take().map(|node| *node).into_iter().collect();
        while let Some(mut node) = pending.pop() {
            detach_owns(&mut node, &mut pending);
            // `node` holds no `Own` links now: dropping it recurses only through its static type.
        }
    }
}

/// Move every directly reachable `Own` payload of `value` into `out`. Without `Own` links a
/// value's nesting is bounded by its (non-recursive) type, so this recursion is shallow.
fn detach_owns(value: &mut Value, out: &mut Vec<Value>) {
    match value {
        Value::Own(own) => out.extend(own.0.take().map(|node| *node)),
        Value::Secret(inner) => detach_owns(inner, out),
        Value::List(items) | Value::Choice(_, _, items) => {
            items.iter_mut().for_each(|item| detach_owns(item, out));
        }
        Value::Map(fields) | Value::Record(_, fields) => {
            fields.values_mut().for_each(|item| detach_owns(item, out));
        }
        _ => {}
    }
}

impl Heap {
    pub(super) fn value_from_host(&mut self, value: EvalValue) -> Value {
        // @sace-calls insert_bytes
        match value {
            EvalValue::Unit => Value::Unit,
            EvalValue::Bool(value) => Value::Bool(value),
            EvalValue::Int(value) => Value::Int(value),
            EvalValue::Int8(value) => Value::Int8(value),
            EvalValue::Int16(value) => Value::Int16(value),
            EvalValue::Int32(value) => Value::Int32(value),
            EvalValue::UInt8(value) => Value::UInt8(value),
            EvalValue::UInt16(value) => Value::UInt16(value),
            EvalValue::UInt32(value) => Value::UInt32(value),
            EvalValue::UInt64(value) => Value::UInt64(value),
            EvalValue::Int128(value) => Value::Int128(value),
            EvalValue::UInt128(value) => Value::UInt128(value),
            EvalValue::Float32(value) => Value::Float32(value),
            EvalValue::Float64(value) => Value::Float64(value),
            EvalValue::String(value) => Value::String(value),
            EvalValue::Decimal(n, scale) => Value::Decimal(n, scale),
            EvalValue::Bytes(bytes) => self.insert_bytes(bytes),
            EvalValue::List(items) => Value::List(
                items
                    .into_iter()
                    .map(|item| self.value_from_host(item))
                    .collect(),
            ),
            EvalValue::Map(items) => Value::Map(
                items
                    .into_iter()
                    .map(|(key, item)| (key, self.value_from_host(item)))
                    .collect(),
            ),
            EvalValue::Record(name, fields) => Value::Record(
                name,
                fields
                    .into_iter()
                    .map(|(key, item)| (key, self.value_from_host(item)))
                    .collect(),
            ),
            EvalValue::Choice(name, variant, payload) => Value::Choice(
                name,
                variant,
                payload
                    .into_iter()
                    .map(|item| self.value_from_host(item))
                    .collect(),
            ),
            EvalValue::PoolHandle {
                pool_id,
                slot,
                r#gen,
            } => Value::PoolHandle {
                pool_id,
                slot,
                r#gen,
            },
        }
    }

    /// Convert to a host value. Aggregates are taken apart with an explicit work stack and
    /// rebuilt from a result stack, so deep `Own` chains cannot overflow the host stack.
    // @sace-calls leaf_to_host
    // @sace-calls into_inner
    // @sace-calls arity
    // @sace-calls finish
    pub(super) fn value_to_host(&self, value: Value) -> EvalValue {
        let mut work = vec![Task::Visit(value)];
        let mut done: Vec<EvalValue> = Vec::new();
        while let Some(task) = work.pop() {
            let (build, children) = match task {
                Task::Visit(Value::Secret(inner)) => (None, vec![*inner]),
                Task::Visit(Value::Own(own)) => (None, vec![own.into_inner()]),
                Task::Visit(Value::List(items)) => (Some(Build::List(items.len())), items),
                Task::Visit(Value::Map(items)) => {
                    let (keys, values) = items.into_iter().unzip();
                    (Some(Build::Map(keys)), values)
                }
                Task::Visit(Value::Record(name, fields)) => {
                    let (keys, values) = fields.into_iter().unzip();
                    (Some(Build::Record(name, keys)), values)
                }
                Task::Visit(Value::Choice(name, variant, payload)) => {
                    (Some(Build::Choice(name, variant, payload.len())), payload)
                }
                Task::Visit(leaf) => {
                    done.push(self.leaf_to_host(leaf));
                    continue;
                }
                Task::Build(build) => {
                    let parts = done.split_off(done.len().saturating_sub(build.arity()));
                    done.push(build.finish(parts));
                    continue;
                }
            };
            work.extend(build.map(Task::Build));
            work.extend(children.into_iter().rev().map(Task::Visit));
        }
        done.pop().unwrap_or(EvalValue::Unit)
    }

    /// A non-aggregate value as a host value.
    // @sace-calls bytes_contents
    // @sace-calls as_i64
    fn leaf_to_host(&self, value: Value) -> EvalValue {
        match value {
            Value::Bool(value) => EvalValue::Bool(value),
            Value::Int(value) => EvalValue::Int(value),
            Value::Int8(value) => EvalValue::Int8(value),
            Value::Int16(value) => EvalValue::Int16(value),
            Value::Int32(value) => EvalValue::Int32(value),
            Value::UInt8(value) => EvalValue::UInt8(value),
            Value::UInt16(value) => EvalValue::UInt16(value),
            Value::UInt32(value) => EvalValue::UInt32(value),
            Value::UInt64(value) => EvalValue::UInt64(value),
            Value::Int128(value) => EvalValue::Int128(value),
            Value::UInt128(value) => EvalValue::UInt128(value),
            Value::Float32(value) => EvalValue::Float32(value),
            Value::Float64(value) => EvalValue::Float64(value),
            Value::String(value) => EvalValue::String(value),
            Value::Decimal(n, scale) => EvalValue::Decimal(n, scale),
            Value::BytesHandle(handle) => EvalValue::Bytes(self.bytes_contents(handle)),
            Value::PoolHandle { .. } => EvalValue::Int(value.as_i64().unwrap_or(-1)),
            Value::StrSlice(bytes) => EvalValue::String(String::from_utf8_lossy(&bytes).into_owned()),
            _ => EvalValue::Unit,
        }
    }
}

/// One step of [`Heap::value_to_host`].
enum Task {
    Visit(Value),
    Build(Build),
}

/// An aggregate waiting for its converted parts.
enum Build {
    List(usize),
    Map(Vec<String>),
    Record(String, Vec<String>),
    Choice(String, String, usize),
}

impl Build {
    fn arity(&self) -> usize {
        match self {
            Self::List(n) | Self::Choice(_, _, n) => *n,
            Self::Map(keys) | Self::Record(_, keys) => keys.len(),
        }
    }

    fn finish(self, parts: Vec<EvalValue>) -> EvalValue {
        match self {
            Self::List(_) => EvalValue::List(parts),
            Self::Map(keys) => EvalValue::Map(keys.into_iter().zip(parts).collect()),
            Self::Record(name, keys) => EvalValue::Record(name, keys.into_iter().zip(parts).collect()),
            Self::Choice(name, variant, _) => EvalValue::Choice(name, variant, parts),
        }
    }
}

/// Exact decimal equality across scales (`1.0 == 1.00`).
fn decimal_eq(a: i128, a_scale: u8, b: i128, b_scale: u8) -> bool {
    let (low, low_scale, high, high_scale) =
        if a_scale <= b_scale { (a, a_scale, b, b_scale) } else { (b, b_scale, a, a_scale) };
    10_i128
        .checked_pow(u32::from(high_scale - low_scale))
        .and_then(|factor| low.checked_mul(factor))
        == Some(high)
}

impl Heap {
    /// Structural `==` / `assertEq`: decimals compare by value, `Bytes` by content, and
    /// records, choices, arrays, maps, secrets and `Own` boxes element by element. Pairs are
    /// walked with an explicit stack, so deep `Own` chains cannot overflow the host stack.
    // @sace-calls decimal_eq
    // @sace-calls bytes_contents
    // @sace-calls get
    pub(super) fn values_equal(&self, left: &Value, right: &Value) -> bool {
        let same_keys = |a: &BTreeMap<String, Value>, b: &BTreeMap<String, Value>| {
            a.len() == b.len() && a.keys().zip(b.keys()).all(|(x, y)| x == y)
        };
        let mut pending = vec![(left, right)];
        while let Some((left, right)) = pending.pop() {
            let equal = match (left, right) {
                (Value::Decimal(a, sa), Value::Decimal(b, sb)) => decimal_eq(*a, *sa, *b, *sb),
                (Value::BytesHandle(a), Value::BytesHandle(b)) => {
                    a == b || self.bytes_contents(*a) == self.bytes_contents(*b)
                }
                (Value::Secret(a), Value::Secret(b)) => {
                    pending.push((a, b));
                    true
                }
                (Value::Own(a), b) => {
                    pending.push((a.get(), b));
                    true
                }
                (a, Value::Own(b)) => {
                    pending.push((a, b.get()));
                    true
                }
                (Value::List(a), Value::List(b)) => {
                    pending.extend(a.iter().zip(b));
                    a.len() == b.len()
                }
                (Value::Map(a), Value::Map(b)) => {
                    pending.extend(a.values().zip(b.values()));
                    same_keys(a, b)
                }
                (Value::Record(na, a), Value::Record(nb, b)) => {
                    pending.extend(a.values().zip(b.values()));
                    na == nb && same_keys(a, b)
                }
                (Value::Choice(ca, va, a), Value::Choice(cb, vb, b)) => {
                    pending.extend(a.iter().zip(b));
                    ca == cb && va == vb && a.len() == b.len()
                }
                _ => left == right,
            };
            if !equal {
                return false;
            }
        }
        true
    }
}
