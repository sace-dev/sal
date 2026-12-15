#![forbid(unsafe_code)]
//! Deterministic, zero-dependency parallel map over slices via `std::thread::scope`.

use std::num::NonZeroUsize;

/// Apply `f` to every element of `items`, preserving element order. Runs serially below
/// `min_len` to avoid thread-spawn overhead on small modules; otherwise splits evenly across
/// available CPU cores.
pub fn par_map<T: Sync, R: Send, F: Fn(&T) -> R + Sync>(
    items: &[T],
    min_len: usize,
    f: F,
) -> Vec<R> {
    if items.len() < min_len {
        return items.iter().map(f).collect();
    }
    let workers = std::thread::available_parallelism()
        .map(NonZeroUsize::get)
        .unwrap_or(1)
        .min(items.len().div_ceil((min_len / 2).max(1)))
        .max(1);
    if workers <= 1 {
        return items.iter().map(f).collect();
    }
    let chunk_size = items.len().div_ceil(workers);
    let f_ref = &f;
    std::thread::scope(|scope| {
        let handles: Vec<_> = items
            .chunks(chunk_size)
            .map(|chunk| scope.spawn(move || chunk.iter().map(f_ref).collect::<Vec<R>>()))
            .collect();
        let mut out = Vec::with_capacity(items.len());
        for handle in handles {
            if let Ok(part) = handle.join() {
                out.extend(part);
            }
        }
        out
    })
}

/// Apply `f` in-place to every element of `items`, collecting per-element results in order.
pub fn par_map_mut<T: Send, R: Send, F: Fn(&mut T) -> R + Sync>(
    items: &mut [T],
    min_len: usize,
    f: F,
) -> Vec<R> {
    if items.len() < min_len {
        return items.iter_mut().map(f).collect();
    }
    let workers = std::thread::available_parallelism()
        .map(NonZeroUsize::get)
        .unwrap_or(1)
        .min(items.len().div_ceil((min_len / 2).max(1)))
        .max(1);
    if workers <= 1 {
        return items.iter_mut().map(f).collect();
    }
    let len = items.len();
    let chunk_size = len.div_ceil(workers);
    let f_ref = &f;
    std::thread::scope(|scope| {
        let handles: Vec<_> = items
            .chunks_mut(chunk_size)
            .map(|chunk| scope.spawn(move || chunk.iter_mut().map(f_ref).collect::<Vec<R>>()))
            .collect();
        let mut out = Vec::with_capacity(len);
        for handle in handles {
            if let Ok(part) = handle.join() {
                out.extend(part);
            }
        }
        out
    })
}

#[cfg(test)]
mod tests {
    use super::{par_map, par_map_mut};

    #[test]
    fn par_map_preserves_order_below_and_above_threshold() {
        let small: Vec<usize> = (0..7).collect();
        assert_eq!(par_map(&small, 16, |&x| x * 3 + 1), vec![1, 4, 7, 10, 13, 16, 19]);
        let large: Vec<usize> = (0..257).collect();
        let expected: Vec<usize> = large.iter().map(|&x| x * x + x).collect();
        assert_eq!(par_map(&large, 16, |&x| x * x + x), expected);
    }

    #[test]
    fn par_map_mut_updates_in_place_deterministically() {
        let mut vals: Vec<usize> = (0..129).collect();
        let prev = par_map_mut(&mut vals, 8, |x| {
            let old = *x;
            *x = old * 2 + 1;
            old
        });
        assert_eq!(prev, (0..129).collect::<Vec<_>>());
        assert_eq!(vals, (0..129).map(|x| x * 2 + 1).collect::<Vec<_>>());
    }
}
