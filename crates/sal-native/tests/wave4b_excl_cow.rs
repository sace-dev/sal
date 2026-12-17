//! Wave 4B-2: proved-`Exclusive` copy-on-write `Own<T>` boxes. A box freshly allocated and then
//! consumed by `unbox(take ..)` (once, in a sequence, in a loop body, a nested `Own<Own<..>>`,
//! a `Tree` node) never calls `sal_rt_own_make_unique` in LLVM `--release` / `--size` IR or in
//! a `--release` / `--size` WebAssembly binary (where the helper is not even linked), while a
//! snapshot (`let s = b`), a clone on one branch of an `if` and an incoming `take` parameter
//! keep it, so each snapshot stays intact. Every backend (Cranelift JIT and AOT, LLVM `-O3` /
//! `-Oz`, WebAssembly dev and release) returns bit-identical values and releases every box.

mod common;

use common::native::{ParityCase, ParityExp, assert_all_backends_parity, fn_ir_body};
use common::{check_sal, node_available};
use sal_native::llvm::{emit_module_llvm_ir, emit_module_llvm_ir_with};
use sal_native::wasm::run_wasm_with_runtime;
use sal_native::{LlvmBuildOptions, LlvmOptLevel, WasmBuildOptions, compile_module_native, compile_module_wasm_with_options};

const TYPES: &str = "record Cell
  v: Int
  next: Own<Int>
end
choice Tree
  Tip
  Node(l: Own<Tree>, v: Int, r: Own<Tree>)
end
extern function sal_rt_live_allocations() returns Int
";

/// Fresh boxes consumed in place: every take is certified `Exclusive`.
const POS: &str = "function fresh(n: Int) returns Int effects [alloc]
  let b = own(Cell(v: n, next: own(n + 1)))
  let c = unbox(take b)
  return c.v * 10 + unbox(c.next)
end
function churn(n: Int) returns Int effects [alloc]
  var acc = 0
  for i in 0..n
    let b = own(Cell(v: i, next: own(i * 2)))
    let c = unbox(take b)
    acc = acc + c.v + unbox(c.next)
  end
  return acc
end
function seq(n: Int) returns Int effects [alloc]
  let a = own(Cell(v: n, next: own(1)))
  let x = unbox(take a)
  let b = own(Cell(v: x.v + 1, next: own(2)))
  let y = unbox(take b)
  let c = own(Cell(v: y.v + 1, next: own(3)))
  let z = unbox(take c)
  return z.v * 100 + unbox(z.next)
end
function nest(n: Int) returns Int effects [alloc]
  let o = own(own(n))
  let inner = unbox(take o)
  return unbox(take inner) + 1
end
function tree(n: Int) returns Int effects [alloc]
  let t = own(Node(l: own(Tip), v: n, r: own(Node(l: own(Tip), v: n + 1, r: own(Tip)))))
  let u = unbox(take t)
  return match u
    case Tip
      0
    case Node(l, v, r)
      v * 3
  end
end
";

/// Shared or possibly shared boxes: every take keeps `make_unique`, and each snapshot survives.
const NEG: &str = "function snap(n: Int) returns Int effects [alloc]
  let b = own(Cell(v: n, next: own(7)))
  let s = b
  let c = unbox(take b)
  return unbox(s).v * 1000 + c.v + unbox(c.next)
end
function cond(n: Int) returns Int effects [alloc]
  let b = own(Cell(v: n, next: own(5)))
  var r = 0
  if n > 2
    let s = b
    r = unbox(s).v
  end
  let c = unbox(take b)
  return c.v + r * 100
end
function param(take b: Own<Cell>) returns Int effects [alloc]
  let c = unbox(take b)
  return c.v + unbox(c.next)
end
function viaParam(n: Int) returns Int effects [alloc]
  let b = own(Cell(v: n, next: own(3)))
  let s = b
  let k = param(take b)
  return k * 1000 + unbox(s).v
end
";

const LEAKS: &str = "function leaks(n: Int) returns Int effects [alloc]
  let r = fresh(n) + churn(n) + seq(n) + nest(n) + tree(n) + snap(n) + cond(n) + viaParam(n)
  if r == -1
    return -1
  end
  return sal_rt_live_allocations()
end
";

const CERTIFIED: [&str; 5] = ["fresh", "churn", "seq", "nest", "tree"];
const KEPT: [&str; 3] = ["snap", "cond", "param"];
const MAKE_UNIQUE: &str = "@\"sal_rt_own_make_unique\"(";

const CASES: &[ParityCase] = &[
    ("fresh", &[4], ParityExp::V(45)),
    ("churn", &[10], ParityExp::V(135)),
    ("seq", &[5], ParityExp::V(703)),
    ("nest", &[41], ParityExp::V(42)),
    ("tree", &[6], ParityExp::V(18)),
    ("snap", &[9], ParityExp::V(9016)),
    ("cond", &[3], ParityExp::V(303)),
    ("cond", &[1], ParityExp::V(1)),
    ("viaParam", &[8], ParityExp::V(11008)),
    ("leaks", &[6], ParityExp::V(0)),
    ("leaks", &[0], ParityExp::V(0)),
];

fn src(parts: &[&str]) -> String {
    parts.concat()
}

fn wasm(source: &str, release: bool) -> Vec<u8> {
    let opts = WasmBuildOptions { release, ..WasmBuildOptions::default() };
    compile_module_wasm_with_options(&check_sal(source), opts).expect("WASM").bytes
}

/// Number of defined functions (the WebAssembly function section's count).
fn wasm_fn_count(bytes: &[u8]) -> u32 {
    let leb = |pos: &mut usize| {
        let (mut v, mut shift) = (0u32, 0);
        loop {
            let b = bytes[*pos];
            *pos += 1;
            v |= u32::from(b & 0x7F) << shift;
            if b & 0x80 == 0 {
                return v;
            }
            shift += 7;
        }
    };
    let mut pos = 8;
    while pos < bytes.len() {
        let id = bytes[pos];
        pos += 1;
        let len = leb(&mut pos) as usize;
        if id == 3 {
            return leb(&mut pos);
        }
        pos += len;
    }
    0
}

#[test]
fn llvm_release_ir_skips_make_unique_only_on_proved_exclusive_takes() {
    let module = check_sal(&src(&[TYPES, POS, NEG, LEAKS]));
    let plain = emit_module_llvm_ir(&module, None).expect("uncertified LLVM IR");
    for opt in [LlvmOptLevel::O3, LlvmOptLevel::Oz] {
        let (ir, _) = emit_module_llvm_ir_with(&module, &LlvmBuildOptions { opt, ..LlvmBuildOptions::default() }).expect("LLVM IR");
        for name in CERTIFIED {
            assert!(fn_ir_body(&plain, name).contains(MAKE_UNIQUE), "{name}: uncertified IR has the CoW check");
            assert!(!fn_ir_body(&ir, name).contains(MAKE_UNIQUE), "{opt:?} {name}: proved Exclusive:\n{}", fn_ir_body(&ir, name));
        }
        for name in KEPT {
            assert!(fn_ir_body(&ir, name).contains(MAKE_UNIQUE), "{opt:?} {name}: must keep make_unique");
        }
    }
}

#[test]
fn wasm_release_unlinks_make_unique_when_every_take_is_exclusive() {
    let pos = src(&[TYPES, POS]);
    let (dev, rel) = (wasm(&pos, false), wasm(&pos, true));
    let (n_rel, n_dev) = (wasm_fn_count(&rel), wasm_fn_count(&dev));
    assert!(n_rel < n_dev, "release unlinks make_unique (and the helpers only it calls): {n_rel} vs {n_dev} functions");
    assert!(rel.len() < dev.len(), "release {} B < dev {} B", rel.len(), dev.len());
    let size = compile_module_wasm_with_options(&check_sal(&pos), WasmBuildOptions { opt_size: true, ..WasmBuildOptions::default() });
    assert_eq!(size.expect("WASM --size").bytes, rel, "--size certifies exactly like --release");
    let neg = src(&[TYPES, NEG]);
    assert_eq!(wasm(&neg, true), wasm(&neg, false), "nothing certified: bit-identical binaries");
    let all = src(&[TYPES, POS, NEG, LEAKS]);
    assert_eq!(wasm_fn_count(&wasm(&all, true)), wasm_fn_count(&wasm(&all, false)), "shared takes keep the helper");
}

#[test]
fn exclusive_and_shared_boxes_agree_on_jit_aot_and_llvm() {
    assert_all_backends_parity("wave4b_excl_cow", &check_sal(&src(&[TYPES, POS, NEG, LEAKS])), CASES, true);
}

#[test]
fn exclusive_and_shared_boxes_agree_on_dev_and_release_wasm() {
    if !node_available() {
        return;
    }
    let all = src(&[TYPES, POS, NEG, LEAKS]);
    let jit = compile_module_native(&check_sal(&all)).expect("JIT");
    let (dev, rel) = (wasm(&all, false), wasm(&all, true));
    for (name, args, want) in CASES {
        let ParityExp::V(v) = want else { continue };
        let got = {
            let _guard = common::lock_and_reset();
            jit.call_i64(name, args).expect("JIT call")
        };
        assert_eq!(got, *v, "JIT {name}{args:?}");
        for (tag, bytes) in [("dev", &dev), ("release", &rel)] {
            let _guard = common::lock_and_reset();
            assert_eq!(run_wasm_with_runtime(bytes, name, args).expect("WASM call"), *v, "WASM {tag} {name}{args:?}");
        }
    }
}
