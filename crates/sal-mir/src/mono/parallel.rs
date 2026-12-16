//! Parallel concrete-item monomorphization for large closure-free modules.

use super::{Mono, MonoError, MonoResult, Work, closures};
use sal_core::ast::Item;
use std::collections::{BTreeSet, VecDeque};
use std::num::NonZeroUsize;
use std::sync::Arc;

struct ChunkOut {
    items: Vec<Item>,
    queue: VecDeque<Work>,
    uses_hash: bool,
    uses_dec_hash: bool,
    used_closures: bool,
}

fn work_name(work: &Work) -> &str {
    match work {
        Work::Fn { name, .. } | Work::Type { name, .. } | Work::Helper { name, .. } => name.as_str(),
        Work::Body { decl, .. } => decl.sig.name.as_str(),
    }
}

/// Lower every concrete top-level item of `resolved_items`. Modules with at least 64 items and
/// no higher-order templates run across OS threads and merge synthesized work in source order;
/// if any chunk encounters closures, fall back to the serial loop for exact closure numbering.
// @sace-calls concrete_item
// @sace-calls push_work
// @sace-calls register
// @sace-calls work_name
pub(super) fn concrete_items(
    mono: &mut Mono,
    resolved_items: &[Item],
    has_templates: bool,
) -> MonoResult<Vec<Item>> {
    let workers = if resolved_items.len() >= 64 && !has_templates {
        std::thread::available_parallelism()
            .map(NonZeroUsize::get)
            .unwrap_or(1)
            .min(resolved_items.len().div_ceil(32))
            .max(1)
    } else {
        1
    };
    if workers > 1 {
        let chunk_size = resolved_items.len().div_ceil(workers);
        let table = Arc::clone(&mono.table);
        let fns = Arc::clone(&mono.fns);
        let reserved = Arc::clone(&mono.reserved);
        let results: Vec<MonoResult<ChunkOut>> = std::thread::scope(|scope| {
            let handles: Vec<_> = resolved_items
                .chunks(chunk_size)
                .map(|chunk| {
                    let (table, fns, reserved) = (Arc::clone(&table), Arc::clone(&fns), Arc::clone(&reserved));
                    scope.spawn(move || {
                        let mut local = Mono {
                            table,
                            fns,
                            names: BTreeSet::new(),
                            reserved,
                            queue: VecDeque::new(),
                            generated: Vec::new(),
                            closures: closures::Closures::default(),
                            uses_hash: false,
                            uses_dec_hash: false,
                        };
                        let mut items = Vec::with_capacity(chunk.len());
                        for item in chunk {
                            if let Some(out) = local.concrete_item(item)? {
                                items.push(out);
                            }
                        }
                        let used_closures = local.closures.next > 0
                            || !local.closures.specs.is_empty()
                            || !local.closures.families.is_empty();
                        Ok(ChunkOut {
                            items,
                            queue: local.queue,
                            uses_hash: local.uses_hash,
                            uses_dec_hash: local.uses_dec_hash,
                            used_closures,
                        })
                    })
                })
                .collect();
            handles
                .into_iter()
                .map(|h| {
                    h.join().unwrap_or_else(|_| {
                        Err(MonoError::Module("monomorphization worker panicked".to_string()))
                    })
                })
                .collect()
        });
        if !results.iter().any(|r| matches!(r, Ok(c) if c.used_closures)) {
            let mut items = Vec::with_capacity(resolved_items.len());
            for res in results {
                let chunk = res?;
                items.extend(chunk.items);
                mono.uses_hash |= chunk.uses_hash;
                mono.uses_dec_hash |= chunk.uses_dec_hash;
                for work in chunk.queue {
                    if mono.register(work_name(&work))? {
                        mono.push_work(work);
                    }
                }
            }
            return Ok(items);
        }
    }
    let mut items = Vec::with_capacity(resolved_items.len());
    for item in resolved_items {
        if let Some(out) = mono.concrete_item(item)? {
            items.push(out);
        }
    }
    Ok(items)
}
