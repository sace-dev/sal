//! Check emitted IR, optimized code, and observable behavior independently.

#![cfg(unix)]

mod backend_parity;

use backend_parity::{checked, temp_dir};
use sal_codegen::aot::link_c_harness_with_libs;
use sal_codegen::llvm::find_clang;
use sal_codegen::{LlvmBuildOptions, LlvmOptLevel, compile_module_llvm_object, compile_module_native};
use std::os::unix::process::ExitStatusExt;
use std::path::Path;
use std::process::Command;

const SAL: &str = "
record Padded
  small: UInt8
  big: UInt64
end
function copyRow(p: Padded) returns Padded
  return p
end
function copyWide(p: Option<UInt128>) returns Option<UInt128>
  return p
end
function step(cur: Option<UInt64>, x: UInt64) returns Option<UInt64>
  if isSome(cur)
    return cur
  end
  return Some(x)
end
function latchLoop(n: Int, x: UInt64) returns UInt64
  var acc: Option<UInt64> = None
  for i in 0..n
    acc = step(acc, x)
  end
  return unwrapOr(acc, 0)
end
function guarded(x: Int) returns Int
  if x < 9223372036854775807
    return x + 1
  end
  return 0
end
function bumpStep(x: Int) returns Int
  return x + 1
end
function bumpLoop(n: Int, x: Int) returns Int
  var v = x
  for i in 0..n
    v = bumpStep(v)
  end
  return v
end
function bitStep(b: Bool, x: UInt64) returns UInt64
  if b
    return (x << 3) | 1
  end
  return x >> 1
end
function signedLo(x: Int, y: Int) returns Int
  return min(x, y)
end
function unsignedHi(x: UInt64, y: UInt64) returns UInt64
  return max(x, y)
end
function signedHi(x: Int, y: Int) returns Int
  if x < y
    return y
  end
  return x
end
function cap(x: UInt64) returns UInt64
  if x > 1024
    return 1024
  end
  return x
end
function decode(x: UInt8) returns Option<Bool>
  return match x
  case 0
    Some(false)
  case 1
    Some(true)
  else
    None
  end
end
function unsafeAdd(go: Int, x: Int) returns Int
  if go != 0
    return x + 1
  end
  return 9
end
function unsafeSub(go: Int, x: Int) returns Int
  if go != 0
    return x - 1
  end
  return 9
end
function unsafeDiv(go: Int, x: Int) returns Int
  if go != 0
    return 1 / x
  end
  return 9
end
function unsafeShift(go: Int, x: Int) returns Int
  if go != 0
    return 1 << x
  end
  return 9
end
";

const VIEWS: &str = "
record Held
  held: Option<UInt64>
end
function readHeld(p: Held) returns UInt64
  return unwrapOr(p.held, 0)
end
function localHeld(p: Held) returns UInt64
  let next = p
  return unwrapOr(next.held, 0)
end
function readElement(s: Slice<Option<UInt64>>) returns UInt64
  return unwrapOr(sliceGet(s, 0), 0)
end
function chooseWide(go: Bool, x: UInt128) returns Option<UInt128>
  if go
    return Some(x)
  end
  return None
end
function echoOpt(p: Option<UInt64>) returns Option<UInt64>
  return p
end
function forwardOpt(p: Option<UInt64>) returns Option<UInt64>
  return echoOpt(p)
end
function forwardElement(s: Slice<Option<UInt64>>) returns Option<UInt64>
  return echoOpt(sliceGet(s, 0))
end
function holdLocal(n: Int, k: Int, x: UInt64) returns Option<UInt64>
  var held: Option<UInt64> = None
  for i in 0..n
    if i == k
      held = Some(x)
    else
      held = held
    end
  end
  return held
end
function holdParam(p: Option<UInt64>, k: Int) returns Option<UInt64>
  let held = p
  if k == 0
    return held
  end
  return Some(42)
end
function holdSlice(s: Slice<Option<UInt64>>) returns Option<UInt64>
  let held = sliceGet(s, 0)
  return held
end
function touchOne(edit s: Slice<Int>) returns Int
  for i in 0..sliceLength(s)
    sliceSet(edit s, i, sliceGet(s, i) + 1)
  end
  return sliceLength(s)
end
function touchTwo(edit a: Slice<Int>, b: Slice<Int>) returns Int
  for i in 0..sliceLength(b)
    sliceSet(edit a, i, sliceGet(b, i))
  end
  return sliceLength(a)
end
function readLength(s: Slice<Int>) returns Int
  return sliceLength(s)
end
function lengthPlusOne(s: Slice<Int>) returns Int
  return bumpStep(readLength(s))
end
function lazyRead(s: Slice<Int>, n: Int) returns Int
  if n == 0
    return 7
  end
  return sliceGet(s, 0)
end
function subLength(s: Slice<Int>, first: Int, stop: Int) returns Int
  return sliceLength(subSlice(s, first, stop))
end
function shifted(s: Slice<Int>) returns Int
  var tail = s
  tail = subSlice(tail, 1, sliceLength(tail))
  return sliceGet(tail, 0)
end
";

const C: &str = r"
#include <stdint.h>
#include <stdlib.h>
#include <signal.h>
typedef int64_t I;
typedef uint64_t U;
typedef struct { I *base; I len, list; } View;
typedef struct { uint8_t small; U big; } Row;
typedef struct { uint8_t tag; __uint128_t big; } Wide;
typedef struct { uint8_t tag, bit; } Flag;
typedef struct { uint8_t tag; U payload; } Opt;
typedef struct { Opt *base; I len, list; } Options;
extern U readHeld(Opt*), localHeld(Opt*), readElement(Options*);
extern I holdLocal(I,I,U,Opt*), holdParam(Opt*,I,Opt*), holdSlice(Options*,Opt*);
extern I subLength(View*,I,I);
extern I touchOne(View*), touchTwo(View*,View*), lazyRead(View*,I), shifted(View*);
extern I unsafeAdd(I,I), unsafeSub(I,I), unsafeDiv(I,I), unsafeShift(I,I), guarded(I);
extern I signedLo(I,I), signedHi(I,I), bumpLoop(I,I), copyRow(Row*,Row*), copyWide(Wide*,Wide*);
extern U latchLoop(I,U), unsignedHi(U,U), cap(U), bitStep(I,U);
extern I decode(uint8_t,Flag*);
static void trapped(int sig) { _Exit(sig == SIGABRT ? 77 : 1); }
int main(int argc, char **argv) {
    signal(SIGABRT, trapped);
    int k = argc > 1 ? atoi(argv[1]) : 0;
    I a[] = {3,7}, b[] = {5,9};
    View x = {a,2,0}, y = {b,2,0}, empty = {0};
    View bad[] = {{a,-1,0},{a,INT64_MIN,0},{a,1,1},{NULL,1,0}};
    if (k > 0 && k <= 4) return touchOne(&bad[k-1]);
    if (k > 4 && k <= 8) return touchTwo(&y,&bad[k-5]);
    if (k > 8 && k <= 12) return lazyRead(&bad[k-9],1);
    if (k == 13) return unsafeAdd(1,INT64_MAX);
    if (k == 14) return unsafeSub(1,INT64_MIN);
    if (k == 15) return unsafeDiv(1,0);
    if (k == 16) return unsafeShift(1,64);
    if (k == 17) return bumpLoop(1,INT64_MAX);
    if (k == 18) return subLength(&(View){NULL,5,0},1,2);
    if (k == 19) return lazyRead(&bad[0],0);
    if (subLength(&empty,0,0) || subLength(&x,1,2)!=1) return 13;
    if (touchOne(&empty) || touchTwo(&empty,&empty) || lazyRead(&empty,0)!=7) return 1;
    if (shifted(&x)!=7 || touchOne(&x)!=2 || a[1]!=8 || touchTwo(&x,&y)!=2 || a[0]!=5) return 2;
    if (unsafeAdd(0,INT64_MAX)!=9 || unsafeSub(0,INT64_MIN)!=9 ||
        unsafeDiv(0,0)!=9 || unsafeShift(0,64)!=9 || guarded(INT64_MAX)) return 3;
    if (latchLoop(0,42) || latchLoop(100,UINT64_MAX)!=UINT64_MAX || bumpLoop(9,-5)!=4) return 4;
    if (signedLo(-3,0)!=-3 || signedHi(-3,0)!=0 || cap(UINT64_MAX)!=1024 ||
        unsignedHi(UINT64_MAX,0)!=UINT64_MAX || bitStep(1,2)!=17 || bitStep(0,4)!=2) return 5;
    Row r = {8,UINT64_MAX}, out = {0};
    copyRow(&r,&out);
    if (out.small!=8 || out.big!=UINT64_MAX) return 6;
    Flag f, t, n;
    decode(0,&f); decode(1,&t); decode(2,&n);
    if (f.tag!=t.tag || f.tag==n.tag || f.bit || !t.bit) return 7;
    Opt poison = {n.tag, UINT64_C(0xaaaaaaaaaaaaaaaa)}, result = poison;
    Options opts = {&poison,1,0};
    if (readHeld(&poison) || localHeld(&poison) || readElement(&opts)) return 31;
    holdParam(&poison,0,&result);
    if (result.tag!=n.tag || result.payload) return 9;
    result = poison;
    holdSlice(&opts,&result);
    if (result.tag!=n.tag || result.payload) return 10;
    holdLocal(8,3,71,&result);
    if (result.tag!=t.tag || result.payload!=71) return 11;
    holdLocal(8,9,71,&result);
    if (result.tag!=n.tag || result.payload) return 12;
    Wide w = {t.tag,((__uint128_t)1<<121)+7}, z = {0};
    copyWide(&w,&z);
    if (z.tag!=w.tag || z.big!=w.big) return 8;
    w.tag=n.tag;
    copyWide(&w,&z);
    return z.tag!=n.tag || z.big!=0;
}
";

fn definition<'a>(ir: &'a str, name: &str) -> &'a str {
    let needle = format!("@{name}(");
    let quoted = format!("@\"{name}\"(");
    ir.split("define ").find(|s| s.lines().next().is_some_and(|l| l.contains(&needle) || l.contains(&quoted)))
        .expect("definition").split("\n}").next().expect("body")
}

fn check_ir(ir: &str, opt: LlvmOptLevel) {
    assert!(!ir.contains("sub_list"));
    for name in ["copyRow", "copyWide", "latchLoop", ".sal.body.step"] {
        let f = definition(ir, name);
        assert!(!f.contains("memcpy"), "{f}");
    }
    assert!(ir.contains("!0 = !{!\"branch_weights\", i32 1, i32 2000}"));
    assert!(ir.lines().filter(|l| l.contains("br i1") && l.contains("trap_label")).all(|l| l.ends_with("!prof !0")));
    assert!(definition(ir, ".sal.body.bumpStep").contains("!prof !0"));
    for helper in [".sal.body.bumpStep", ".sal.body.readLength"] {
        assert_eq!(definition(ir, helper).contains("alwaysinline"), opt == LlvmOptLevel::O3);
    }
    let wide = definition(ir, "chooseWide");
    assert_eq!(!wide.contains("br i1"), cfg!(target_arch = "x86_64"), "{wide}");
    if cfg!(target_arch = "x86_64") {
        assert!(wide.matches("select i1").count() == 2 && !wide.contains("memcpy"), "{wide}");
    }
    // The loop selects exactly a tag and payload. Only foreign inputs need masking.
    assert!(!definition(ir, "latchLoop").contains("switch "));
    for name in ["readHeld", "localHeld"] {
        let f = definition(ir, name);
        assert_eq!(f.matches("select i1").count(), 1, "{f}");
        assert!(!f.contains("switch "), "{f}");
    }
    let local = definition(ir, "holdLocal");
    assert_eq!(local.matches("select i1").count(), 2, "{local}");
    let param = definition(ir, ".sal.body.holdParam");
    assert_eq!(param.matches("select i1").count(), 3, "{param}");
    let slice = definition(ir, ".sal.body.holdSlice");
    assert_eq!(slice.matches("select i1").count(), 1, "{slice}");
    let len = definition(ir, ".sal.body.readLength");
    assert_eq!(len.matches("load i64").count(), 1, "{len}");
    for op in ["smin", "smax", "umin", "umax"] {
        assert!(ir.contains(&format!("call i64 @\"llvm.{op}.i64\"")), "{op}");
    }
    for name in ["guarded", "bitStep", "decode"] {
        let f = definition(ir, name);
        assert!(f.contains("select i1") && !f.contains("br i1") && !f.contains("switch "), "{f}");
    }
    let guarded = definition(ir, "guarded");
    assert!(guarded.contains("add i64") && !guarded.contains("nsw") && !guarded.contains("nuw"));
    for name in ["unsafeAdd", "unsafeSub", "unsafeDiv", "unsafeShift"] {
        let f = definition(ir, name);
        assert!(f.contains("label %then") && f.contains("!prof !0"), "{f}");
    }
    let one = definition(ir, ".sal.body.touchOne");
    assert_eq!(one.matches("load ptr, ptr %p0").count(), 1, "{one}");
    assert!(!one.contains("icmp uge") && !one.contains("icmp eq ptr"), "{one}");
    let two = definition(ir, ".sal.body.touchTwo");
    assert_eq!(two.matches("icmp uge i64").count(), 1, "{two}");
}

fn optimized(dir: &Path, clang: &Path, ir: &str, obj: &Path) {
    let src = dir.join("turbo.ll");
    std::fs::write(&src, ir).expect("IR");
    let out = Command::new(clang).args(["-O3", "-S", "-emit-llvm"]).arg(src)
        .args(["-o", "-"]).output().expect("optimize");
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let text = String::from_utf8(out.stdout).expect("LLVM text");
    let latch = definition(&text, "latchLoop");
    assert!(!latch.contains("alloca") && !latch.contains("memcpy") && !latch.contains("[7 x i8]"), "{latch}");
    let caller = definition(&text, "lengthPlusOne");
    assert!(!caller.lines().any(|l| l.contains("call ") && (l.contains("readLength") || l.contains("bumpStep"))), "{caller}");
    let bump = definition(&text, "bumpLoop");
    assert!(!bump.lines().any(|l| l.contains("call ") && l.contains("bumpStep")), "{bump}");
    if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        let dump = Command::new("objdump").arg("-d").arg(obj).output().expect("objdump");
        let asm = String::from_utf8(dump.stdout).expect("assembly");
        let code = asm.split("<latchLoop>:").nth(1).expect("loop").split("\n\n").next().expect("body");
        assert!(!code.contains("%rsp") && !code.contains("%rbp") && !code.contains("push"), "{code}");
    }
}

#[test]
fn wrapping_and_trapping_jit() {
    let jit = compile_module_native(&checked(SAL)).expect("JIT");
    for (name, x) in [("unsafeAdd", i64::MAX), ("unsafeSub", i64::MIN), ("unsafeDiv", 0), ("unsafeShift", 64)] {
        assert_eq!(jit.call_i64(name, &[0, x]).ok(), Some(9));
        assert!(jit.call_i64(name, &[1, x]).is_err(), "{name}");
    }
    assert_eq!(jit.call_i64("guarded", &[i64::MAX]).ok(), Some(0));
    assert_eq!(jit.call_i64("latchLoop", &[0, 42]).ok(), Some(0));
    assert_eq!(jit.call_i64("latchLoop", &[100, -1]).ok(), Some(-1));
    assert!(jit.call_i64("bumpLoop", &[1, i64::MAX]).is_err());
}

#[test]
fn optimized_loop_and_foreign_entries() {
    let Some(clang) = find_clang() else { return };
    // A loop-free helper above 64 MIR nodes, called both as an internal and a private body.
    let adds = "  v = v + 1\n".repeat(20);
    let medium = format!("function medium(x: Int) returns Int\n  var v = x\n{adds}  return v\nend\n
function viaMedium(x: Int) returns Int
  return medium(x)
end
");
    let module = checked(&format!("{SAL}{VIEWS}{medium}"));
    let dir = temp_dir("turbo");
    let obj = dir.join("turbo.o");
    let exe = dir.join("run");
    for opt in [LlvmOptLevel::O3, LlvmOptLevel::Oz] {
        let art = compile_module_llvm_object(&module, &LlvmBuildOptions { opt, ..Default::default() }).expect("LLVM");
        check_ir(&art.ir, opt);
        let roots = ["viaMedium", "forwardOpt", "forwardElement", "decode"];
        let solo = LlvmBuildOptions { opt, entries: Some(roots.map(String::from).into()), ..Default::default() };
        let internal = compile_module_llvm_object(&module, &solo).expect("internal helper");
        for helper in [definition(&art.ir, ".sal.body.medium"), definition(&internal.ir, "medium")] {
            assert_eq!(helper.contains("alwaysinline"), opt == LlvmOptLevel::O3, "{helper}");
        }
        let echo = definition(&internal.ir, "echoOpt");
        assert!(!echo.contains("select i1"), "{echo}");
        assert!(definition(&art.ir, ".sal.body.echoOpt").contains("select i1"));
        std::fs::write(&obj, internal.object_bytes).expect("internal object");
        let forward = r"
#include <stdint.h>
typedef struct { uint8_t tag; uint64_t payload; } Opt;
typedef struct { Opt *base; int64_t len, list; } View;
typedef struct { uint8_t tag, bit; } Flag;
extern int64_t forwardOpt(Opt*,Opt*), forwardElement(View*,Opt*), decode(uint8_t,Flag*);
int main(void) {
    Flag n;
    decode(2,&n);
    Opt poison = {n.tag, UINT64_C(0xaaaaaaaaaaaaaaaa)}, out = poison;
    forwardOpt(&poison,&out);
    if (out.tag!=n.tag || out.payload) return 1;
    out = poison;
    forwardElement(&(View){&poison,1,0},&out);
    return out.tag!=n.tag || out.payload || poison.payload!=UINT64_C(0xaaaaaaaaaaaaaaaa);
}
";
        link_c_harness_with_libs(&obj, &[], &[], forward, &exe).expect("link forwarding");
        assert!(Command::new(&exe).status().expect("forwarded None").success(), "{opt:?}");
        std::fs::write(&obj, art.object_bytes).expect("object");
        if opt == LlvmOptLevel::O3 { optimized(&dir, &clang, &art.ir, &obj); }
        link_c_harness_with_libs(&obj, &[], &[], C, &exe).expect("link");
        let status = Command::new(&exe).status().expect("valid");
        assert!(status.success(), "{opt:?}: {status}");
        for case in 1..=19 {
            let status = Command::new(&exe).arg(case.to_string()).status().expect("invalid");
            assert_eq!((status.signal(), status.code()), (None, Some(77)), "{opt:?}: {case} {status}");
        }
    }
    let _ = std::fs::remove_dir_all(dir);
}
