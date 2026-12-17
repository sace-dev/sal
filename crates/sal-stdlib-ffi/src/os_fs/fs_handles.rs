#![forbid(unsafe_code)]
//! The one handle table of every durable `stdlib::fs` resource (`File`, `Dir`, `StagedWrite`)
//! and the process-wide per-inode mutation gates of open files.
//!
//! All three kinds share [`FS_HANDLES`]. Handles are never reused, so one number names at most
//! one resource of one kind, and a handle passed to another kind's call (a `File` to `dir_*` or
//! `staged_*`, a `Dir` to `file_*`, ...) is always `ERR_INVALID_HANDLE`, never a different
//! resource.
//!
//! Two `File` handles opened on the same file (same device and inode, whatever the path) share
//! one gate from [`inode_gate`], so `append_all` / `write_all_at` / `truncate` through either
//! handle serialize: appends never tear or reuse an offset. The gate table holds only `Weak`
//! references and drops stale entries whenever it adds one.

use super::durable::OpenFile;
use super::staged::Staged;
use crate::handles::{ERR_INVALID_HANDLE, ERR_LIMIT, HandleTable};
use std::collections::BTreeMap;
use std::fs::File;
use std::sync::{Arc, Mutex, PoisonError, Weak};

/// A staged write's slot (`None` once committed or aborted by a concurrent call).
pub(crate) type StagedSlot = Arc<Mutex<Option<Staged>>>;

/// One live durable `stdlib::fs` resource.
pub(crate) enum FsHandle {
    /// An open regular file (`must record File`).
    File(Arc<OpenFile>),
    /// An open directory (`must record Dir`).
    Dir(Arc<File>),
    /// A staged replacement (`must record StagedWrite` / `SyncedWrite`).
    Staged(StagedSlot),
}

/// The kind of an [`FsHandle`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum FsKind {
    /// [`FsHandle::File`].
    File,
    /// [`FsHandle::Dir`].
    Dir,
    /// [`FsHandle::Staged`].
    Staged,
}

impl FsHandle {
    /// The kind of `self`.
    const fn kind(&self) -> FsKind {
        match self {
            Self::File(_) => FsKind::File,
            Self::Dir(_) => FsKind::Dir,
            Self::Staged(_) => FsKind::Staged,
        }
    }
}

/// Every open durable `stdlib::fs` handle, of every kind.
static FS_HANDLES: HandleTable<FsHandle> = HandleTable::new();

/// Weak references to the per-inode mutation gates, by `(device, inode)`.
type GateMap = BTreeMap<(u64, u64), Weak<Mutex<()>>>;

/// The mutation gate of every open file, by `(device, inode)`.
static INODE_GATES: Mutex<GateMap> = Mutex::new(BTreeMap::new());

/// Stores `val` under a fresh handle; `ERR_LIMIT` (and `val` dropped) on handle exhaustion.
pub(crate) fn insert_fs(val: FsHandle) -> Result<i64, i32> {
    match FS_HANDLES.insert(val) {
        0 => Err(ERR_LIMIT),
        h => Ok(h),
    }
}

/// Runs `pick` on live handle `h`; `ERR_INVALID_HANDLE` when `h` is dead or `pick` declines.
fn pick_fs<R>(h: i64, pick: impl FnOnce(&FsHandle) -> Option<R>) -> Result<R, i32> {
    FS_HANDLES.with(h, pick).flatten().ok_or(ERR_INVALID_HANDLE)
}

// @sace-calls pick_fs
/// The open file of handle `h` (`ERR_INVALID_HANDLE` for any other kind).
pub(crate) fn open_file_of(h: i64) -> Result<Arc<OpenFile>, i32> {
    pick_fs(h, |v| if let FsHandle::File(f) = v { Some(Arc::clone(f)) } else { None })
}

// @sace-calls pick_fs
/// The open directory of handle `h` (`ERR_INVALID_HANDLE` for any other kind).
pub(crate) fn open_dir_of(h: i64) -> Result<Arc<File>, i32> {
    pick_fs(h, |v| if let FsHandle::Dir(d) = v { Some(Arc::clone(d)) } else { None })
}

// @sace-calls pick_fs
/// The staged-write slot of handle `h` (`ERR_INVALID_HANDLE` for any other kind).
pub(crate) fn staged_slot_of(h: i64) -> Result<StagedSlot, i32> {
    pick_fs(h, |v| if let FsHandle::Staged(s) = v { Some(Arc::clone(s)) } else { None })
}

// @sace-calls remove_if
// @sace-calls kind
/// Takes handle `h` out of the table when it is of kind `kind`; it is dead from then on.
pub(crate) fn remove_fs(h: i64, kind: FsKind) -> Option<FsHandle> {
    FS_HANDLES.remove_if(h, |v| v.kind() == kind)
}

// @sace-calls count_where
// @sace-calls kind
/// The number of live handles of kind `kind`, saturated to `i64`.
pub(crate) fn live_fs_count(kind: FsKind) -> i64 {
    i64::try_from(FS_HANDLES.count_where(|v| v.kind() == kind)).unwrap_or(i64::MAX)
}

/// The mutation gate shared by every open handle on file `id` (`(device, inode)`).
pub(crate) fn inode_gate(id: (u64, u64)) -> Arc<Mutex<()>> {
    let mut gates = INODE_GATES.lock().unwrap_or_else(PoisonError::into_inner);
    if let Some(gate) = gates.get(&id).and_then(Weak::upgrade) {
        return gate;
    }
    gates.retain(|_, gate| gate.strong_count() > 0);
    let gate = Arc::new(Mutex::new(()));
    gates.insert(id, Arc::downgrade(&gate));
    gate
}

/// The number of tracked per-inode gates (live or not yet pruned), for leak assertions.
#[must_use]
pub fn inode_gate_count() -> usize {
    INODE_GATES.lock().unwrap_or_else(PoisonError::into_inner).len()
}
