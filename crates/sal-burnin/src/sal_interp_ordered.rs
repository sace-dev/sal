//! Insertion-ordered `Map` / `Set` and FIFO `Queue` handles, mirroring the runtime's ordered
//! tables: overwriting a key keeps its first position, removal shifts later entries down,
//! and an absent key or value never splits a shared (aliased) buffer. Map values and queue
//! elements own their child handles (see `sal_interp_slots.rs`); keys and set elements never do.

use super::{Family, Heap, as_index, length};
use crate::sal_interp::{Eval, SalFault, Value, runtime};
use std::rc::Rc;

impl Heap {
    // @sace-calls values_equal
    fn map_position(&self, handle: i64, key: &Value) -> Option<usize> {
        self.maps.get(&handle)?.iter().position(|(k, _)| self.values_equal(k, key))
    }

    // @sace-calls values_equal
    fn set_position(&self, handle: i64, value: &Value) -> Option<usize> {
        self.sets.get(&handle)?.iter().position(|v| self.values_equal(v, value))
    }

    // @sace-calls ensure_live
    // @sace-calls family_call
    // @sace-calls store
    // @sace-calls map_position
    // @sace-calls retain_slot
    // @sace-calls release_slot
    // @sace-calls split
    pub(super) fn map_call(&mut self, name: &str, args: &[Value]) -> Eval {
        let op = name.strip_prefix("map").unwrap_or_default();
        self.ensure_live(Family::Map, op, args)?;
        if let Some(value) = self.family_call(Family::Map, op, args) {
            return Ok(value);
        }
        let value = match (op, args) {
            ("Length", [Value::Int(handle)]) => length(self.maps.get(handle).map_or(0, |m| m.len())),
            ("Get", [Value::Int(handle), key]) => {
                let key = self.store(*handle, key)?;
                let map = self.maps.get(handle).ok_or(SalFault::StaleHandle)?;
                let pos = self.map_position(*handle, &key).ok_or(SalFault::Bounds)?;
                let read = map.get(pos).ok_or(SalFault::Bounds)?.1.clone();
                self.retain_slot(*handle, read)?
            }
            ("Has", [Value::Int(handle), key]) => {
                let key = self.store(*handle, key)?;
                Value::Bool(self.map_position(*handle, &key).is_some())
            }
            ("Set" | "Insert", [Value::Int(handle), key, value]) => {
                let (key, value) = (self.store(*handle, key)?, self.store(*handle, value)?);
                if !self.maps.contains_key(handle) {
                    return Ok(Value::Int(0));
                }
                let value = self.retain_slot(*handle, value)?;
                self.split(Family::Map, *handle)?;
                let pos = self.map_position(*handle, &key);
                let Some(map) = self.maps.get_mut(handle) else {
                    return Ok(Value::Int(0));
                };
                let map = Rc::make_mut(map);
                let old = match pos.and_then(|pos| map.get_mut(pos)) {
                    Some(entry) => Some(std::mem::replace(&mut entry.1, value)),
                    None => {
                        map.push((key, value));
                        None
                    }
                };
                if let Some(old) = old {
                    self.release_slot(*handle, old);
                }
                Value::Int(1)
            }
            ("Remove", [Value::Int(handle), key]) => {
                let key = self.store(*handle, key)?;
                let Some(pos) = self.map_position(*handle, &key) else {
                    return Ok(Value::Bool(false));
                };
                self.split(Family::Map, *handle)?;
                let removed = self.maps.get_mut(handle).map(|map| Rc::make_mut(map).remove(pos).1);
                if let Some(old) = removed.clone() {
                    self.release_slot(*handle, old);
                }
                Value::Bool(removed.is_some())
            }
            ("KeyAt" | "ValAt", [Value::Int(handle), Value::Int(index)]) => {
                let map = self.maps.get(handle).ok_or(SalFault::StaleHandle)?;
                let (key, value) = map.get(as_index(*index)).ok_or(SalFault::Bounds)?;
                if op == "KeyAt" { key.clone() } else { self.retain_slot(*handle, value.clone())? }
            }
            _ => return Err(runtime(format!("unbound map operation {name}"))),
        };
        Ok(value)
    }

    // @sace-calls ensure_live
    // @sace-calls family_call
    // @sace-calls store
    // @sace-calls set_position
    pub(super) fn set_call(&mut self, name: &str, args: &[Value]) -> Eval {
        let op = name.strip_prefix("set").unwrap_or_default();
        self.ensure_live(Family::Set, op, args)?;
        if let Some(value) = self.family_call(Family::Set, op, args) {
            return Ok(value);
        }
        let value = match (op, args) {
            ("Length", [Value::Int(handle)]) => length(self.sets.get(handle).map_or(0, |s| s.len())),
            ("Contains", [Value::Int(handle), value]) => {
                let value = self.store(*handle, value)?;
                Value::Bool(self.set_position(*handle, &value).is_some())
            }
            ("Insert", [Value::Int(handle), value]) => {
                let value = self.store(*handle, value)?;
                let fresh = self.set_position(*handle, &value).is_none();
                let inserted = self.sets.get_mut(handle).filter(|_| fresh).map(|set| {
                    Rc::make_mut(set).push(value);
                });
                Value::Int(i64::from(inserted.is_some()))
            }
            ("Remove", [Value::Int(handle), value]) => {
                let value = self.store(*handle, value)?;
                let pos = self.set_position(*handle, &value);
                let removed = pos.zip(self.sets.get_mut(handle)).map(|(pos, set)| {
                    Rc::make_mut(set).remove(pos);
                });
                Value::Bool(removed.is_some())
            }
            ("GetAt", [Value::Int(handle), Value::Int(index)]) => {
                let set = self.sets.get(handle).ok_or(SalFault::StaleHandle)?;
                set.get(as_index(*index)).ok_or(SalFault::Bounds)?.clone()
            }
            _ => return Err(runtime(format!("unbound set operation {name}"))),
        };
        Ok(value)
    }

    // @sace-calls ensure_live
    // @sace-calls family_call
    // @sace-calls store
    // @sace-calls retain_slot
    // @sace-calls split
    pub(super) fn queue_call(&mut self, name: &str, args: &[Value]) -> Eval {
        let op = name.strip_prefix("queue").unwrap_or_default();
        self.ensure_live(Family::Queue, op, args)?;
        if let Some(value) = self.family_call(Family::Queue, op, args) {
            return Ok(value);
        }
        let value = match (op, args) {
            ("Length", [Value::Int(handle)]) => {
                length(self.queues.get(handle).map_or(0, |q| q.len()))
            }
            ("Push", [Value::Int(handle), value]) => {
                let value = self.store(*handle, value)?;
                if !self.queues.contains_key(handle) {
                    return Ok(Value::Int(0));
                }
                let value = self.retain_slot(*handle, value)?;
                self.split(Family::Queue, *handle)?;
                let Some(queue) = self.queues.get_mut(handle) else {
                    return Ok(Value::Int(0));
                };
                let queue = Rc::make_mut(queue);
                queue.push_back(value);
                length(queue.len())
            }
            // An empty queue traps without splitting a shared buffer; a pop moves the front's
            // children out (R4), a peek hands out fresh aliases of them (R5).
            ("Pop", [Value::Int(handle)]) => {
                if self.queues.get(handle).ok_or(SalFault::StaleHandle)?.is_empty() {
                    return Err(SalFault::Bounds);
                }
                self.split(Family::Queue, *handle)?;
                let queue = self.queues.get_mut(handle).ok_or(SalFault::StaleHandle)?;
                Rc::make_mut(queue).pop_front().ok_or(SalFault::Bounds)?
            }
            ("Peek", [Value::Int(handle)]) => {
                let queue = self.queues.get(handle).ok_or(SalFault::StaleHandle)?;
                let read = queue.front().ok_or(SalFault::Bounds)?.clone();
                self.retain_slot(*handle, read)?
            }
            _ => return Err(runtime(format!("unbound queue operation {name}"))),
        };
        Ok(value)
    }
}
