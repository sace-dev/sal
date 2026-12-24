//! Structural-hash runtime helper attachment and AST function walker shared by the source
//! emitters.
//!
//! [`attach_hash_helpers`] emits native helpers for `sal_rt_hash_init` / `sal_rt_hash_mix`
//! (bit-identical to `runtime::own`: FNV-1a seed, SplitMix64 finalizer) and `sal_rt_dec_hash`
//! (bit-identical to `runtime::decimal`) only when the module referenced them.

#![forbid(unsafe_code)]

use super::p111_walk::{Node, walk_expr, walk_stmts};
use sal_core::ast::{ContractClause, FnDecl};

/// The `Decimal` structural-hash primitive (declared only when a `Decimal` is hashed).
pub(super) const DEC_HASH: &str = "sal_rt_dec_hash";

/// Which structural-hash externs a module declared.
#[derive(Debug, Clone, Copy, Default)]
pub(super) struct HashUse {
    /// `sal_rt_hash_init` / `sal_rt_hash_mix`.
    pub(super) mix: bool,
    /// `sal_rt_dec_hash`.
    pub(super) dec: bool,
}

/// Visits every node of `f`'s body and of its `requires` / `ensures` clauses.
// @sace-calls walk_stmts
// @sace-calls walk_expr
pub(super) fn walk_fn(f: &FnDecl, visit: &mut dyn FnMut(Node<'_>)) {
    walk_stmts(&f.body, visit);
    for clause in &f.contracts {
        let (ContractClause::Requires(expr, _) | ContractClause::Ensures(expr, _) | ContractClause::Decreases(expr, _)) = clause;
        walk_expr(expr, visit);
    }
}

const C_HASH: &str = "#include <stdint.h>\n\
static inline uint64_t sal_rt_hash_init(void) { return UINT64_C(0xcbf29ce484222325); }\n\
static inline uint64_t sal_rt_hash_mix(uint64_t acc, int64_t word) {\n\
    uint64_t z = (acc * UINT64_C(0x100000001b3)) ^ ((uint64_t)word + UINT64_C(0x9e3779b97f4a7c15));\n\
    z = (z ^ (z >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);\n\
    z = (z ^ (z >> 27)) * UINT64_C(0x94d049bb133111eb);\n\
    return z ^ (z >> 31);\n}\n";

const RUST_HASH: &str = "\nfn sal_rt_hash_init() -> u64 {\n    0xcbf2_9ce4_8422_2325\n}\n\n\
fn sal_rt_hash_mix(acc: u64, word: i64) -> u64 {\n\
    let mut z = acc.wrapping_mul(0x0000_0100_0000_01b3) ^ (word as u64).wrapping_add(0x9e37_79b9_7f4a_7c15);\n\
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);\n\
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);\n\
    z ^ (z >> 31)\n}\n";

const SWIFT_HASH: &str = "\nfunc sal_rt_hash_init() -> UInt64 { 0xcbf29ce484222325 }\n\n\
func sal_rt_hash_mix(_ acc: UInt64, _ word: Int64) -> UInt64 {\n\
    var z = (acc &* 0x100000001b3) ^ (UInt64(bitPattern: word) &+ 0x9e3779b97f4a7c15)\n\
    z = (z ^ (z >> 30)) &* 0xbf58476d1ce4e5b9\n\
    z = (z ^ (z >> 27)) &* 0x94d049bb133111eb\n\
    return z ^ (z >> 31)\n}\n";

const KOTLIN_HASH: &str = "\nfun sal_rt_hash_init(): ULong = 0xcbf29ce484222325uL\n\n\
fun sal_rt_hash_mix(acc: ULong, word: Long): ULong {\n\
    var z = (acc * 0x100000001b3uL) xor (word.toULong() + 0x9e3779b97f4a7c15uL)\n\
    z = (z xor (z shr 30)) * 0xbf58476d1ce4e5b9uL\n\
    z = (z xor (z shr 27)) * 0x94d049bb133111ebuL\n\
    return z xor (z shr 31)\n}\n";

const JS_HASH: &str = "\nfunction sal_rt_hash_init() { return 0xcbf29ce484222325n; }\n\n\
function sal_rt_hash_mix(acc, word) {\n\
  const m = (x) => BigInt.asUintN(64, x);\n\
  let z = m(acc * 0x100000001b3n) ^ m(BigInt.asUintN(64, word) + 0x9e3779b97f4a7c15n);\n\
  z = m((z ^ (z >> 30n)) * 0xbf58476d1ce4e5b9n);\n\
  z = m((z ^ (z >> 27n)) * 0x94d049bb133111ebn);\n\
  return z ^ (z >> 31n);\n}\n";

/// `sal_rt_dec_hash` folds a `Decimal` exactly like `runtime::decimal` and the interpreter:
/// trailing zeros are stripped from the 128-bit mantissa (`1.50`, `1.5` and `1.500` agree; zero
/// hashes as `(0, 0)`), then `[mantissa_lo, mantissa_hi, scale]` are mixed. C11 places it after
/// the `SalDecimal` typedef.
pub(super) const C_DEC_HASH: &str = "static inline uint64_t sal_rt_dec_hash(uint64_t acc, SalDecimal value) {\n\
    sal_i128 m = value.mantissa;\n\
    int64_t scale = (int64_t)value.scale;\n\
    while (scale > 0 && m % 10 == 0) { m /= 10; scale--; }\n\
    sal_u128 bits = (sal_u128)m;\n\
    acc = sal_rt_hash_mix(acc, (int64_t)(uint64_t)bits);\n\
    acc = sal_rt_hash_mix(acc, (int64_t)(uint64_t)(bits >> 64));\n\
    return sal_rt_hash_mix(acc, scale);\n}\n\n";

const RUST_DEC_HASH: &str = "\nfn sal_rt_dec_hash(acc: u64, value: SalDecimal) -> u64 {\n\
    let (mut m, mut scale) = (value.mantissa, value.scale);\n\
    while scale > 0 && m % 10 == 0 {\n        m /= 10;\n        scale -= 1;\n    }\n\
    let bits = m as u128;\n\
    let acc = sal_rt_hash_mix(acc, bits as u64 as i64);\n\
    let acc = sal_rt_hash_mix(acc, (bits >> 64) as u64 as i64);\n\
    sal_rt_hash_mix(acc, i64::from(scale))\n}\n";

/// Foundation's `Decimal` exposes no 128-bit mantissa, so Swift rebuilds it from the plain
/// decimal text (two's complement over `hi:lo` words).
const SWIFT_DEC_HASH: &str = "\nfunc sal_rt_dec_hash(_ acc: UInt64, _ value: Decimal) -> UInt64 {\n\
    let text = salCheckDec(value).description\n\
    let neg = text.hasPrefix(\"-\")\n\
    let parts = (neg ? String(text.dropFirst()) : text).split(separator: \".\", omittingEmptySubsequences: false)\n\
    var digits = Array((parts.first ?? \"0\").utf8)\n\
    var scale: Int64 = 0\n\
    if parts.count > 1 { digits += Array(parts[1].utf8); scale = Int64(parts[1].utf8.count) }\n\
    while scale > 0, digits.last == UInt8(ascii: \"0\") { digits.removeLast(); scale -= 1 }\n\
    var lo: UInt64 = 0\n\
    var hi: UInt64 = 0\n\
    for d in digits {\n\
        let wide = lo.multipliedFullWidth(by: 10)\n\
        let sum = wide.low.addingReportingOverflow(UInt64(d &- 48))\n\
        lo = sum.partialValue\n\
        hi = hi &* 10 &+ wide.high &+ (sum.overflow ? 1 : 0)\n\
    }\n\
    if neg && (lo | hi) != 0 { lo = ~lo &+ 1; hi = ~hi &+ (lo == 0 ? 1 : 0) }\n\
    let h = sal_rt_hash_mix(sal_rt_hash_mix(acc, Int64(bitPattern: lo)), Int64(bitPattern: hi))\n\
    return sal_rt_hash_mix(h, scale)\n}\n";

const KOTLIN_DEC_HASH: &str = "\nfun sal_rt_dec_hash(acc: ULong, value: BigDecimal): ULong {\n\
    var v = if (value.signum() == 0) BigDecimal.ZERO else value.stripTrailingZeros()\n\
    if (v.scale() < 0) v = v.setScale(0)\n\
    val m = v.unscaledValue()\n\
    val h = sal_rt_hash_mix(sal_rt_hash_mix(acc, m.toLong()), m.shiftRight(64).toLong())\n\
    return sal_rt_hash_mix(h, v.scale().toLong())\n}\n";

const JS_DEC_HASH: &str = "\nfunction sal_rt_dec_hash(acc, value) {\n\
  let m = value.m, s = value.s;\n\
  while (s > 0 && m % 10n === 0n) { m /= 10n; s -= 1; }\n\
  const bits = BigInt.asUintN(128, m);\n\
  const h = sal_rt_hash_mix(sal_rt_hash_mix(acc, BigInt.asIntN(64, bits)), BigInt.asIntN(64, bits >> 64n));\n\
  return sal_rt_hash_mix(h, BigInt(s));\n}\n";

/// `code` plus the target's native structural-hash helpers the module uses (C prepends them so
/// they precede every caller and emits `sal_rt_dec_hash` itself; the other targets resolve
/// top-level functions in any order).
pub(super) fn attach_hash_helpers(target: &'static str, code: String, uses: HashUse) -> String {
    let (helpers, dec) = match target {
        "c" => return if uses.mix { format!("{C_HASH}{code}") } else { code },
        "rust" => (RUST_HASH, RUST_DEC_HASH),
        "swift" => (SWIFT_HASH, SWIFT_DEC_HASH),
        "kotlin" => (KOTLIN_HASH, KOTLIN_DEC_HASH),
        "js" => (JS_HASH, JS_DEC_HASH),
        _ => ("", ""),
    };
    let code = if uses.mix { code + helpers } else { code };
    if uses.dec { code + dec } else { code }
}
