//! Insertion-ordered slot storage with `O(log n)` removal for the `Map` / `Set` runtimes.
//!
//! A removed entry leaves a tombstone instead of shifting every later entry, a Fenwick tree
//! over the live flags answers "the `k`-th live entry" (`mapKeyAt` / `mapValAt` / `setGetAt`) in
//! `O(log n)`, and the slots are compacted (in order) once tombstones outnumber live entries,
//! so a drain of `n` entries in any order costs `O(n log n)` instead of `O(n^2)`. Iteration
//! order and the dense insertion-order positions seen by callers are exactly those of a
//! shifting vector.

#![forbid(unsafe_code)]

/// Smallest slot count worth compacting (below it, tombstones are cheaper than a rebuild).
const MIN_COMPACT: usize = 32;

/// Insertion-ordered entries with tombstones and a live-count Fenwick tree.
#[derive(Clone)]
pub(crate) struct Tomb<E> {
    slots: Vec<Option<E>>,
    /// 1-based Fenwick tree of live flags (`tree[0]` unused; `tree.len() == slots.len() + 1`
    /// once anything was pushed, empty before).
    tree: Vec<usize>,
    live: usize,
}

impl<E> Default for Tomb<E> {
    fn default() -> Self {
        Self::new()
    }
}

/// Lowest set bit of `i` (`i > 0`).
const fn low_bit(i: usize) -> usize {
    i & i.wrapping_neg()
}

impl<E> Tomb<E> {
    /// Empty storage (allocates nothing).
    pub(crate) const fn new() -> Self {
        Self { slots: Vec::new(), tree: Vec::new(), live: 0 }
    }

    /// Live entries.
    pub(crate) const fn len(&self) -> usize {
        self.live
    }

    /// Live entries among slots `0..n`.
    fn prefix(&self, mut n: usize) -> usize {
        let mut sum = 0;
        while n > 0 {
            sum += self.tree.get(n).copied().unwrap_or(0);
            n -= low_bit(n);
        }
        sum
    }

    // @sace-calls prefix
    // @sace-calls low_bit
    /// Append `entry`, returning its slot position.
    pub(crate) fn push(&mut self, entry: E) -> usize {
        if self.tree.is_empty() {
            self.tree.push(0);
        }
        let pos = self.slots.len();
        let i = pos + 1;
        let node = 1 + self.prefix(i - 1) - self.prefix(i - low_bit(i));
        self.slots.push(Some(entry));
        self.tree.push(node);
        self.live += 1;
        pos
    }

    pub(crate) fn get(&self, pos: usize) -> Option<&E> {
        self.slots.get(pos).and_then(Option::as_ref)
    }

    pub(crate) fn get_mut(&mut self, pos: usize) -> Option<&mut E> {
        self.slots.get_mut(pos).and_then(Option::as_mut)
    }

    // @sace-calls low_bit
    /// Tombstone slot `pos`, returning its entry (`None` if already dead or out of range).
    pub(crate) fn take(&mut self, pos: usize) -> Option<E> {
        let entry = self.slots.get_mut(pos)?.take()?;
        self.live -= 1;
        let mut i = pos + 1;
        while let Some(node) = self.tree.get_mut(i) {
            *node -= 1;
            i += low_bit(i);
        }
        Some(entry)
    }

    /// `true` once tombstones outnumber live entries (the caller then [`Tomb::compact`]s and
    /// re-indexes its keys).
    pub(crate) fn needs_compact(&self) -> bool {
        self.slots.len() >= MIN_COMPACT && self.slots.len() - self.live > self.live
    }

    // @sace-calls low_bit
    /// Drop every tombstone (live entries keep their relative order) and rebuild the tree.
    pub(crate) fn compact(&mut self) {
        self.slots.retain(Option::is_some);
        let n = self.slots.len();
        self.tree = vec![1; n + 1];
        if let Some(root) = self.tree.first_mut() {
            *root = 0;
        }
        for i in 1..=n {
            let j = i + low_bit(i);
            if j <= n {
                let add = self.tree.get(i).copied().unwrap_or(0);
                if let Some(parent) = self.tree.get_mut(j) {
                    *parent += add;
                }
            }
        }
        self.live = n;
    }

    /// Slot position of the `rank`-th live entry (0-based insertion order).
    fn select(&self, rank: usize) -> Option<usize> {
        if rank >= self.live {
            return None;
        }
        let (mut pos, mut rest) = (0, rank + 1);
        let mut step = self.tree.len().next_power_of_two();
        while step > 0 {
            let next = pos + step;
            if let Some(&count) = self.tree.get(next).filter(|&&c| c < rest) {
                pos = next;
                rest -= count;
            }
            step /= 2;
        }
        Some(pos)
    }

    // @sace-calls select
    /// The `rank`-th live entry in insertion order.
    pub(crate) fn nth(&self, rank: usize) -> Option<&E> {
        self.get(self.select(rank)?)
    }

    /// Live entries with their slot positions, in insertion order.
    pub(crate) fn iter(&self) -> impl Iterator<Item = (usize, &E)> + '_ {
        self.slots.iter().enumerate().filter_map(|(pos, e)| Some((pos, e.as_ref()?)))
    }

    /// Live entries, in insertion order.
    pub(crate) fn iter_mut(&mut self) -> impl Iterator<Item = &mut E> + '_ {
        self.slots.iter_mut().filter_map(Option::as_mut)
    }
}

#[cfg(test)]
mod tests {
    use super::Tomb;

    /// Ranks, removals and compaction match a shifting `Vec` model exactly.
    #[test]
    fn tombstones_match_a_shifting_vec() {
        let mut tomb = Tomb::default();
        let mut model: Vec<u32> = Vec::new();
        let mut pos = Vec::new();
        for v in 0..200_u32 {
            pos.push(tomb.push(v));
            model.push(v);
        }
        for v in (0..200_u32).filter(|v| v % 3 != 1) {
            let p = pos.iter().position(|&p| tomb.get(p) == Some(&v)).and_then(|i| pos.get(i).copied());
            assert_eq!(p.and_then(|p| tomb.take(p)), Some(v));
            model.retain(|&m| m != v);
            for (rank, want) in model.iter().enumerate().step_by(7) {
                assert_eq!(tomb.nth(rank), Some(want));
            }
            assert_eq!(tomb.len(), model.len());
            if tomb.needs_compact() {
                tomb.compact();
                pos = tomb.iter().map(|(p, _)| p).collect();
            }
        }
        assert_eq!(tomb.iter().map(|(_, &v)| v).collect::<Vec<_>>(), model);
        assert_eq!(tomb.nth(model.len()), None);
        tomb.push(999);
        assert_eq!(tomb.nth(model.len()), Some(&999));
    }
}
