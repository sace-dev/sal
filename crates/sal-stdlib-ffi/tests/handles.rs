//! `HandleTable<T>`: never-reused handles, clean stale / double close, thread safety, and the
//! stable error-code table.

use sal_stdlib_ffi::handles::{
    ERR_CRYPTO, ERR_EOF, ERR_INVALID_ARG, ERR_INVALID_HANDLE, ERR_IO, ERR_LIMIT, ERR_NOT_FOUND, ERR_OK, ERR_PERMISSION,
    ERR_POLICY, ERR_SQL, ERR_TIMEOUT, ERROR_CODES, HandleTable, error_name,
};

mod common;

use sal_stdlib_ffi::{sal_std_version, stdlib_jit_symbols};
use std::collections::BTreeSet;
use std::sync::Arc;
use std::thread;

// @sace-calls new
// @sace-calls insert
// @sace-calls len
// @sace-calls is_empty
// @sace-calls with
#[test]
fn handles_start_at_one_and_increase() {
    let table = HandleTable::new();
    assert!(table.is_empty());
    let handles: Vec<i64> = (0..5).map(|i| table.insert(format!("v{i}"))).collect();
    assert_eq!(handles, vec![1, 2, 3, 4, 5]);
    assert_eq!(table.len(), 5);
    assert!(!table.is_empty());
    assert_eq!(table.with(3, String::clone).as_deref(), Some("v2"));
}

// @sace-calls default
// @sace-calls insert
// @sace-calls remove
// @sace-calls with
#[test]
fn removed_handles_are_never_reused() {
    let table = HandleTable::default();
    let a = table.insert(10_u32);
    assert_eq!(table.remove(a), Some(10));
    let b = table.insert(20_u32);
    assert_ne!(a, b, "a closed handle must not come back");
    assert!(b > a);
    assert_eq!(table.with(a, |v| *v), None, "the stale handle does not see the new value");
    assert_eq!(table.with(b, |v| *v), Some(20));
}

// @sace-calls insert
// @sace-calls contains
// @sace-calls remove
// @sace-calls with
// @sace-calls with_mut
// @sace-calls len
#[test]
fn double_remove_and_unknown_handles_fail_cleanly() {
    let table = HandleTable::new();
    let h = table.insert(vec![1_u8, 2, 3]);
    assert!(table.contains(h));
    assert_eq!(table.remove(h), Some(vec![1, 2, 3]));
    assert_eq!(table.remove(h), None, "double close");
    assert!(!table.contains(h));
    for bad in [0, -1, i64::MIN, i64::MAX, h + 1] {
        assert_eq!(table.remove(bad), None);
        assert_eq!(table.with(bad, Vec::len), None);
        assert_eq!(table.with_mut(bad, Vec::clear), None);
    }
    let status = table.with(h, |_| ERR_OK).unwrap_or(ERR_INVALID_HANDLE);
    assert_eq!(status, ERR_INVALID_HANDLE);
    assert_eq!(table.len(), 0);
}

// @sace-calls insert
// @sace-calls with_mut
// @sace-calls with
#[test]
fn with_mut_updates_in_place() {
    let table = HandleTable::new();
    let h = table.insert(Vec::<i64>::new());
    for i in 0..4 {
        assert_eq!(table.with_mut(h, |v| v.push(i)), Some(()));
    }
    assert_eq!(table.with(h, |v| v.iter().sum::<i64>()), Some(6));
}

// @sace-calls insert
// @sace-calls with
#[test]
fn a_panicking_closure_does_not_break_the_table() {
    let table = Arc::new(HandleTable::new());
    let h = table.insert(1_i32);
    let worker = Arc::clone(&table);
    let joined = thread::spawn(move || worker.with(h, |_| -> i32 { panic!("closure panic") })).join();
    assert!(joined.is_err(), "the closure panicked under the lock");
    assert_eq!(table.with(h, |v| *v), Some(1), "poisoning is recovered");
    assert_eq!(table.insert(2), h + 1);
}

// @sace-calls insert
// @sace-calls with
// @sace-calls remove
// @sace-calls len
#[test]
fn concurrent_inserts_reads_and_removes_are_consistent() {
    const THREADS: i64 = 8;
    const PER_THREAD: i64 = 500;
    let table = Arc::new(HandleTable::new());
    let workers: Vec<_> = (0..THREADS)
        .map(|t| {
            let table = Arc::clone(&table);
            thread::spawn(move || {
                let mut kept = Vec::new();
                for i in 0..PER_THREAD {
                    let value = t * PER_THREAD + i;
                    let h = table.insert(value);
                    assert_eq!(table.with(h, |v| *v), Some(value));
                    if i % 2 == 0 {
                        assert_eq!(table.remove(h), Some(value));
                        assert_eq!(table.remove(h), None);
                    } else {
                        kept.push((h, value));
                    }
                }
                kept
            })
        })
        .collect();
    let mut kept = Vec::new();
    for worker in workers {
        kept.extend(worker.join().unwrap_or_default());
    }
    let unique: BTreeSet<i64> = kept.iter().map(|(h, _)| *h).collect();
    assert_eq!(unique.len(), kept.len(), "no handle was handed out twice");
    assert_eq!(kept.len(), usize::try_from(THREADS * PER_THREAD / 2).unwrap_or_default());
    assert_eq!(table.len(), kept.len());
    for (h, value) in &kept {
        assert_eq!(table.with(*h, |v| *v), Some(*value));
    }
    assert_eq!(table.insert(-1), THREADS * PER_THREAD + 1, "handles stay dense and monotonic");
}

// @sace-calls error_name
#[test]
fn error_codes_are_stable_and_named() {
    use sal_stdlib_ffi::handles::{ERR_HTTP_CONNECT, ERR_HTTP_INVALID_URL, ERR_HTTP_PROTOCOL, ERR_HTTP_TLS};
    let codes = [
        ERR_OK, ERR_INVALID_HANDLE, ERR_INVALID_ARG, ERR_IO, ERR_NOT_FOUND, ERR_PERMISSION, ERR_TIMEOUT, ERR_EOF, ERR_CRYPTO,
        ERR_POLICY, ERR_SQL, ERR_LIMIT, ERR_HTTP_INVALID_URL, ERR_HTTP_CONNECT, ERR_HTTP_TLS, ERR_HTTP_PROTOCOL,
    ];
    assert_eq!(codes, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 20, 21, 22, 23]);
    assert_eq!(ERROR_CODES.map(|(c, _)| c), codes);
    assert_eq!(error_name(ERR_INVALID_HANDLE), "invalid_handle");
    assert_eq!(error_name(ERR_LIMIT), "limit");
    assert_eq!(error_name(ERR_HTTP_TLS), "http_tls");
    assert_eq!(error_name(99), "unknown");
}

// @sace-calls stdlib_jit_symbols
// @sace-calls sal_std_version
// @sace-calls link_runtime
#[test]
fn jit_symbols_export_the_version() {
    common::link_runtime();
    assert_eq!(sal_std_version(), 10105);
    let symbols = stdlib_jit_symbols();
    let names: BTreeSet<&str> = symbols.iter().map(|(name, _)| *name).collect();
    assert_eq!(names.len(), symbols.len(), "names are unique");
    assert!(symbols.iter().all(|(name, addr)| name.starts_with("sal_std_") && !addr.is_null()));
    assert!(symbols.iter().any(|(name, addr)| *name == "sal_std_version" && *addr == sal_std_version as *const u8));
}

fn collect_sal_std_externs(dir: &std::path::Path, out: &mut BTreeSet<String>) {
    let entries = std::fs::read_dir(dir).expect("read stdlib dir");
    for entry in entries.filter_map(Result::ok) {
        let path = entry.path();
        if path.is_dir() {
            collect_sal_std_externs(&path, out);
        } else if path.extension().is_some_and(|e| e == "sal") {
            let src = std::fs::read_to_string(&path).expect("read stdlib .sal");
            for line in src.lines() {
                let decl = line.trim_start();
                if let Some(rest) = decl.strip_prefix("private ").unwrap_or(decl).strip_prefix("extern function ")
                    && let Some(name) = rest.split('(').next()
                    && name.starts_with("sal_std_")
                {
                    out.insert(name.to_owned());
                }
            }
        }
    }
}

// @sace-calls collect_sal_std_externs
// @sace-calls stdlib_jit_symbols
// @sace-calls stdlib_root
#[test]
fn stdlib_jit_symbols_match_every_sal_std_extern_bijectively() {
    let mut declared = BTreeSet::new();
    collect_sal_std_externs(&common::stdlib_root(), &mut declared);
    assert!(declared.len() >= 160, "expected full stdlib extern surface, got {}", declared.len());
    assert!(declared.contains("sal_std_http_request"), "HTTP exports must be covered");

    let registered: BTreeSet<String> = stdlib_jit_symbols()
        .iter()
        .map(|(name, _)| (*name).to_owned())
        .filter(|name| name != "sal_std_version")
        .collect();
    let missing_from_jit: Vec<&String> = declared.difference(&registered).collect();
    let extra_in_jit: Vec<&String> = registered.difference(&declared).collect();
    assert!(missing_from_jit.is_empty(), "declared in stdlib/*.sal but missing from JIT registry: {missing_from_jit:?}");
    assert!(extra_in_jit.is_empty(), "registered in JIT registry but not declared in stdlib/*.sal: {extra_in_jit:?}");
}
