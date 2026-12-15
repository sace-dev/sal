use super::{Eval, SalFault, Value};

const DEFAULT_CAPACITY: usize = 65_536;
const MAX_GENERATION: u32 = 0x7fff_ffff;

struct Slot {
    generation: u32,
    value: Option<Value>,
}

pub(super) struct Pool {
    capacity: usize,
    live: usize,
    slots: Vec<Slot>,
    free: Vec<u32>,
}

impl Pool {
    pub(super) fn new(capacity: Option<usize>) -> Self {
        Self {
            capacity: capacity.unwrap_or(DEFAULT_CAPACITY),
            live: 0,
            slots: Vec::new(),
            free: Vec::new(),
        }
    }

    pub(super) fn live_count(&self) -> usize {
        self.live
    }

    pub(super) fn capacity(&self) -> usize {
        self.capacity
    }

    pub(super) fn allocate(&mut self, pool_id: i64, value: Value) -> Eval {
        let pool_id = u64::try_from(pool_id).map_err(|_| SalFault::StaleHandle)?;
        if let Some(index) = self.free.pop() {
            let slot = usize::try_from(index).map_err(|_| SalFault::Bounds)?;
            let entry = self.slots.get_mut(slot).ok_or(SalFault::StaleHandle)?;
            entry.value = Some(value);
            self.live += 1;
            return Ok(Value::PoolHandle {
                pool_id,
                slot,
                r#gen: u64::from(entry.generation),
            });
        }
        let slot = self.slots.len();
        if slot >= self.capacity || u32::try_from(slot).is_err() {
            return Ok(Value::Int(-1));
        }
        self.slots.push(Slot {
            generation: 0,
            value: Some(value),
        });
        self.live += 1;
        Ok(Value::PoolHandle {
            pool_id,
            slot,
            r#gen: 0,
        })
    }

    pub(super) fn get(&self, pool_id: i64, id: &Value) -> Eval<Option<&Value>> {
        let Some((index, generation)) = decode(pool_id, id)? else {
            return Ok(None);
        };
        let slot = self
            .slots
            .get(usize::try_from(index).map_err(|_| SalFault::StaleHandle)?)
            .ok_or(SalFault::StaleHandle)?;
        if slot.generation != generation {
            return Err(SalFault::StaleHandle);
        }
        slot.value.as_ref().map(Some).ok_or(SalFault::StaleHandle)
    }

    /// Replace (`Some`) or free (`None`) live slot `id`, returning the displaced value; a stale,
    /// already-freed or capacity-miss `id` changes nothing (`None`), as in the runtime.
    pub(super) fn update(&mut self, pool_id: i64, id: &Value, value: Option<Value>) -> Eval<Option<Value>> {
        let Some((index, generation)) = decode(pool_id, id)? else {
            return Ok(None);
        };
        let Some(slot) = usize::try_from(index).ok().and_then(|i| self.slots.get_mut(i))
            .filter(|slot| slot.generation == generation && slot.value.is_some())
        else {
            return Ok(None);
        };
        let freed = value.is_none();
        let old = std::mem::replace(&mut slot.value, value);
        if freed {
            self.live -= 1;
            slot.generation += 1;
            if generation < MAX_GENERATION {
                self.free.push(index);
            }
        }
        Ok(old)
    }

    /// The live slot values, consuming the pool (its drop releases their children).
    pub(super) fn into_values(self) -> impl Iterator<Item = Value> {
        self.slots.into_iter().filter_map(|slot| slot.value)
    }
}

fn decode(pool: i64, id: &Value) -> Eval<Option<(u32, u32)>> {
    if matches!(id, Value::PoolHandle { pool_id, .. } if Ok(*pool_id) != u64::try_from(pool)) {
        return Err(SalFault::StaleHandle);
    }
    let packed = id.as_i64().ok_or(SalFault::StaleHandle)?;
    // The runtime reserves -1 for a capacity miss.
    if packed == -1 {
        return Ok(None);
    }
    let bits = u64::try_from(packed).map_err(|_| SalFault::StaleHandle)?;
    let index = u32::try_from(bits & u64::from(u32::MAX)).map_err(|_| SalFault::StaleHandle)?;
    let generation = u32::try_from(bits >> 32).map_err(|_| SalFault::StaleHandle)?;
    Ok(Some((index, generation)))
}
