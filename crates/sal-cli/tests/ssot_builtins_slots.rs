//! SSOT consolidation Wave 1F regressions (declarative `BUILTIN_SPECS`, `builtins::types`,
//! `builtins::slot_rules`): a generic `Pool<t>` reaches `poolDrop` through monomorphization
//! (the old `mono` container table lacked it), a namespaced `record Own` no longer captures the
//! built-in `Own<T>` (nor a namespaced `hash` the polymorphic `hash`), dropped multi-word
//! `List` / `Map` / `Set` handles trap like single-word ones (`L6`), an array of 100 container
//! handles is released at scope exit (`MAX_ALIAS_ELEMS` = 256, `L10`), and `sal check` rejects
//! a container element over `MAX_SLOT_WORDS`.

use sal_codegen::jit::compile_module_native;
use sal_codegen::runtime::{reset_runtime_state, sal_rt_live_allocations};
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::{Mutex, PoisonError};

static RT_LOCK: Mutex<()> = Mutex::new(());

const TYPES: &str = "record Point\n  x: Int\n  y: Int\nend\n";

/// `poolDrop` on a generic `Pool<t>` (instantiated at a one-word and a multi-word element).
const GENERIC_POOL: &str = r"
function close<t>(edit p: Pool<t>) returns Bool effects [alloc]
  return poolDrop(p)
end

function closeInts(n: Int) returns Int effects [alloc]
  var p: Pool<Int> = poolNew()
  let id = poolAlloc(p, n)
  let r = poolGet(p, id)
  if close(edit p)
    return r
  end
  return 0
end

function closePoints(n: Int) returns Int effects [alloc]
  var p: Pool<Point> = poolNew()
  let id = poolAlloc(p, Point(x: n, y: 2))
  let r = poolGet(p, id).x
  if close(edit p)
    return r + 1
  end
  return 0
end
";

/// `L6`: every op on a dropped multi-word container traps (a live clone keeps the buffer, so
/// only the dropped handle is stale).
const STALE_WORDS: &str = r"
function listPushAfterDrop(n: Int) returns Int effects [alloc]
  let xs: List<Point> = listNew()
  listPush(xs, Point(x: 1, y: 2))
  let keep = listClone(xs)
  listDrop(xs)
  listPush(xs, Point(x: n, y: 4))
  listDrop(keep)
  return 7
end

function mapSetAfterDrop(n: Int) returns Int effects [alloc]
  let m: Map<UInt64, Point> = mapNew()
  mapSet(m, 1, Point(x: 1, y: 2))
  let keep = mapClone(m)
  mapDrop(m)
  mapSet(m, 2, Point(x: n, y: 4))
  mapDrop(keep)
  return 7
end

function mapHasAfterDrop(n: Int) returns Int effects [alloc]
  let m: Map<UInt64, Point> = mapNew()
  mapSet(m, 1, Point(x: n, y: 2))
  let keep = mapClone(m)
  mapDrop(m)
  let found = mapHas(m, 1)
  mapDrop(keep)
  if found
    return 1
  end
  return 7
end

function setInsertAfterDrop(n: Int) returns Int effects [alloc]
  let s: Set<UInt128> = setNew()
  setInsert(s, 1)
  let keep = setClone(s)
  setDrop(s)
  setInsert(s, 2)
  setDrop(keep)
  return 7
end

function liveWords(n: Int) returns Int effects [alloc]
  let xs: List<Point> = listNew()
  listPush(xs, Point(x: n, y: 4))
  let m: Map<UInt64, Point> = mapNew()
  mapSet(m, 1, Point(x: n, y: 2))
  let s: Set<UInt128> = setNew()
  setInsert(s, 1)
  let r = listLength(xs) + mapLength(m) + setLength(s)
  listDrop(xs)
  mapDrop(m)
  setDrop(s)
  return r + n
end
";

/// `namespace ns { record Own .. }` keeps the built-in `Own<T>` (and a namespaced `hash` the
/// polymorphic `hash`) reachable by bare name.
const NAMESPACED: &str = r"
namespace ns
  record Own
    x: Int
  end

  public function peek(o: Own<Int>) returns Int
    return unbox(o) + 1
  end

  public function hash(x: Int) returns Int
    return x
  end
end

function boxed(n: Int) returns Int effects [alloc]
  let b = own(n)
  return ns::peek(b)
end

function hashed(n: Int) returns Int
  let h = hash(n)
  if h == hash(n)
    return n
  end
  return 0
end
";

/// `(function, argument, result or `None` for a trap)`; every result leaves nothing live.
type Case = (&'static str, i64, Option<i64>);

/// 100 distinct `List<Int>` handles owned only by one array local (a call result, so no
/// element temporary of the caller shares them), all released at its scope exit: the old
/// 64-element release limit leaked every one.
fn hundred_lists() -> String {
    let lists = vec!["listNew()"; 100].join(", ");
    format!(
        "function makeLists(n: Int) returns Array<List<Int>, 100> effects [alloc]\n  return [{lists}]\nend\n\n\
         function hundredLists(n: Int) returns Int effects [alloc]\n  let ls = makeLists(n)\n  \
         return arrayLength(ls) + listLength(arrayGet(ls, 99)) + n\nend\n"
    )
}

fn run_cases(src: &str, cases: &[Case]) {
    let module = sal_core::parse_module(src).unwrap_or_else(|e| panic!("parse: {e}\n{src}"));
    sal_core::check_module(&module).unwrap_or_else(|e| panic!("check: {e:?}"));
    let compiled = compile_module_native(&module).unwrap_or_else(|e| panic!("JIT compile: {e:?}"));
    let _guard = RT_LOCK.lock().unwrap_or_else(PoisonError::into_inner);
    for &(name, arg, want) in cases {
        reset_runtime_state();
        match (compiled.call_i64(name, &[arg]), want) {
            (Ok(got), Some(w)) => {
                assert_eq!(got, w, "JIT {name}({arg})");
                assert_eq!(sal_rt_live_allocations(), 0, "JIT {name}({arg}) leaked runtime allocations");
            }
            (Err(_), None) => {}
            (got, want) => panic!("JIT {name}({arg}): got {got:?}, want {want:?}"),
        }
    }
    reset_runtime_state();
}

#[test]
fn generic_pool_reaches_pool_drop_after_monomorphization() {
    run_cases(&[TYPES, GENERIC_POOL].concat(), &[("closeInts", 41, Some(41)), ("closePoints", 41, Some(42))]);
}

#[test]
fn dropped_multi_word_containers_trap_like_single_word_ones() {
    let cases: &[Case] = &[
        ("listPushAfterDrop", 3, None),
        ("mapSetAfterDrop", 3, None),
        ("mapHasAfterDrop", 3, None),
        ("setInsertAfterDrop", 3, None),
        ("liveWords", 4, Some(7)),
    ];
    run_cases(&[TYPES, STALE_WORDS].concat(), cases);
}

#[test]
fn namespaced_builtin_names_keep_the_builtins() {
    run_cases(NAMESPACED, &[("boxed", 5, Some(6)), ("hashed", 9, Some(9))]);
}

#[test]
fn arrays_of_up_to_256_handles_are_released_at_scope_exit() {
    run_cases(&hundred_lists(), &[("hundredLists", 3, Some(103))]);
}

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        let path = std::env::temp_dir().join(format!("sal_ssot_builtins_{tag}_{}", std::process::id()));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create temp dir");
        Self(path)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// `(success, stderr)` of `sal check` on `src`.
fn sal_check(dir: &TempDir, name: &str, src: &str) -> (bool, String) {
    let path = dir.0.join(format!("{name}.sal"));
    fs::write(&path, src).expect("write source");
    let out = Command::new(env!("CARGO_BIN_EXE_sal")).arg("check").arg(&path).output().expect("sal check");
    (out.status.success(), format!("{}{}", String::from_utf8_lossy(&out.stderr), String::from_utf8_lossy(&out.stdout)))
}

#[test]
fn sal_check_rejects_container_elements_over_the_slot_limit() {
    let dir = TempDir::new("slots");
    let body = |ty: &str| format!("function f() returns Int effects [alloc]\n  let xs: List<{ty}> = listNew()\n  return listLength(xs)\nend\n");
    let big = format!("record Big\n  a: Array<Int, 4097>\nend\n{}", body("Big"));
    let map = "function g() returns Int effects [alloc]\n  let m: Map<Int, Array<Int32, 8200>> = mapNew()\n  return mapLength(m)\nend\n".to_string();
    for (name, src) in [("array", body("Array<Int, 4097>")), ("record", big), ("map", map)] {
        let (ok, err) = sal_check(&dir, name, &src);
        assert!(!ok && err.contains("slot limit"), "{name}: `sal check` must reject the oversized slot: {err}");
    }
    let (ok, err) = sal_check(&dir, "fits", &body("Array<Int, 4096>"));
    assert!(ok, "a 4096-word element fits the slot limit: {err}");
}
