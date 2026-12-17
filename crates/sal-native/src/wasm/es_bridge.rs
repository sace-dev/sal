//! ES2022 host loader generator for SAL WebAssembly 1.0 binaries, including a
//! standalone exact `BigInt` `Decimal128` host runtime when `"env"` imports are used.

use std::fmt::Write as _;
use sal_core::symbols::js::JS_DANGEROUS_PROPS;
use sal_mir::mir::{MirFunction, MirModule};
use super::es_views;

mod marshal;

#[cfg(test)]
mod marshal_tests;

/// How the loader hands a result back to JS.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExportRet {
    /// Returned as the engine converts it (`BigInt` for `i64`, `Number` otherwise).
    Plain,
    /// `UInt64`: an unsigned `BigInt` (`BigInt.asUintN(64, r)`), never negative.
    U64,
    /// `UInt32`: an unsigned `Number` (`r >>> 0`), never negative.
    U32,
    /// `Bool`: a real JS `boolean`.
    Bool,
    /// `Int128` / `UInt128`: a `BigInt` read back from a 16-byte `sret` buffer, allocated on the
    /// shadow stack when the caller passes none (never linear-memory address 0).
    Wide { signed: bool },
    /// Any other aggregate: written through a caller-supplied `sret` pointer to this many
    /// bytes, validated to lie inside linear memory and never be address 0.
    Sret(u32),
    /// `String` handle: decoded as strict UTF-8 into a JS string, then dropped.
    Str,
    /// `Bytes` handle: copied out into a fresh `Uint8Array`, then dropped.
    Bytes,
    /// Exchanges a `Secret<String>` / `Secret<Bytes>`: the loader binds a throwing stub.
    Withheld,
}

/// How the loader coerces one exported parameter from JS to WebAssembly.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExportParam {
    /// `Bool` passed by value (WASM `i64`): canonicalized via `p ? 1n : 0n`.
    Bool,
    /// Other `i64` scalar: coerced via `BigInt(p)`.
    I64,
    /// `i32` / `f32` / `f64` scalar or linear-memory pointer: coerced via `Number(p)`.
    Num,
    /// `String`: a well-formed JS string copied in as UTF-8, dropped after the call.
    Str,
    /// `Bytes`: a `Uint8Array` copied in, dropped after the call.
    Bytes,
}

/// One exported function as the loader sees it: name, `(parameter, coercion)` pairs (the
/// loader names them positionally), and how its result comes back.
pub struct ExportSig<'a> {
    pub name: &'a str,
    pub params: Vec<(&'a str, ExportParam)>,
    pub ret: ExportRet,
}

/// Loader helpers the resolved object owns.
const LOADER_KEYS: &[&str] = &["memory", "exports", "views", "liveAllocations", "resetRuntime"];

/// Whether a SAL export named `name` is reachable only as `loaded.exports[name]`: a loader
/// helper, or a `sal_core::symbols::js` dangerous key, so it can neither make the result
/// thenable (`then`) nor shadow a loader helper, the prototype or a coercion method.
fn is_loader_reserved(name: &str) -> bool {
    LOADER_KEYS.contains(&name) || JS_DANGEROUS_PROPS.contains(&name)
}

/// Result buffers: `outPtr` validates a caller-supplied `sret` address (rejecting read-only
/// `rodata` when present, matching `EntryGuard`), `wideRet` reads a 128-bit integer result
/// (allocating its buffer on the shadow stack when none is given).
fn render_result_helpers(rodata_span: Option<(u32, u32)>) -> String {
    let rodata_check = match rodata_span {
        Some((r_base, _)) => format!(
            "    if (at + size > {r_base}) throw new RangeError('SAL result pointer must stay below read-only data at {r_base}, got ' + p);\n"
        ),
        None => String::new(),
    };
    format!(
        "  const outPtr = (p, size) => {{\n    \
  const at = Number(p);\n    \
  if (!Number.isSafeInteger(at) || at <= 0 || exports.memory.buffer.byteLength < at + size) \
throw new RangeError('SAL result pointer must address ' + size + ' bytes of linear memory above 0, got ' + p);\n\
{rodata_check}    \
  return at;\n  \
}};\n  \
const wideRet = (p, signed, run) => {{\n    \
  const own = p === undefined, sp = exports.__sal_sp_get();\n    \
  const at = own ? (sp - 16) & ~15 : outPtr(p, 16);\n    \
  if (own && at <= 0) throw new RangeError('SAL shadow stack exhausted');\n    \
  if (own) exports.__sal_sp_set(at);\n    \
  try {{\n      \
    run(at);\n      \
    const v = new globalThis.DataView(exports.memory.buffer);\n      \
    const bits = (v.getBigUint64(at + 8, true) << 64n) | v.getBigUint64(at, true);\n      \
    return signed ? BigInt.asIntN(128, bits) : bits;\n    \
  }} finally {{ if (own) exports.__sal_sp_set(sp); }}\n  \
}};\n"
    )
}

/// `sal_rt_dec_hash` over a host `[mantissa, scale]` pair, bit-identical to `runtime::decimal`:
/// trailing zeros stripped, then `[mantissa_lo, mantissa_hi, scale]` folded with the FNV-1a /
/// SplitMix64 `sal_rt_hash_mix`.
const JS_DEC_HASH_HOST: &str = r#"function salHostDecHash(acc, [m, s]) {
  const u = (x) => BigInt.asUintN(64, x);
  const mix = (h, word) => {
    let z = u(u(h) * 0x100000001b3n) ^ u(u(word) + 0x9e3779b97f4a7c15n);
    z = u((z ^ (z >> 30n)) * 0xbf58476d1ce4e5b9n);
    z = u((z ^ (z >> 27n)) * 0x94d049bb133111ebn);
    return z ^ (z >> 31n);
  };
  while (0 < s && m % 10n === 0n) { m /= 10n; s--; }
  const bits = BigInt.asUintN(128, m);
  return BigInt.asIntN(64, [BigInt.asIntN(64, bits), BigInt.asIntN(64, bits >> 64n), BigInt(s)].reduce(mix, acc));
}
"#;

const JS_DECIMAL_HOST: &str = r#"export function createDecimalHost() {
  const MAX_COEFF = 10n ** 34n - 1n;
  const I64_MIN = -(1n << 63n), I64_MAX = (1n << 63n) - 1n, U64_MAX = (1n << 64n) - 1n;
  let nextId = 1n, arithErr = false;
  const decs = new Map(), handles = [], keepSet = new Set();
  const norm = (m, s) => {
    if (m === 0n) return [0n, 0];
    while (0 < s && m % 10n === 0n) { m /= 10n; s--; }
    if (s < 0 || 28 < s || m < -MAX_COEFF || MAX_COEFF < m) return null;
    return [m, s];
  };
  const alloc = (d) => {
    if (!d) { arithErr = true; return 0n; }
    const id = nextId++; decs.set(id, d); handles.push(id); return id;
  };
  const cmpVal = (a, b) => {
    const l = a[0] * (10n ** BigInt(b[1])), r = b[0] * (10n ** BigInt(a[1]));
    return l < r ? -1n : r < l ? 1n : 0n;
  };
  const parseF64 = (x) => {
    if (!Number.isFinite(x)) return null;
    let s = String(x).trim(), neg = false, exp = 0;
    if (s.startsWith('-')) { neg = true; s = s.slice(1); }
    const ei = s.search(/[eE]/);
    if (0 <= ei) { exp = Number(s.slice(ei + 1)); s = s.slice(0, ei); }
    const dot = s.indexOf('.');
    const digits = 0 <= dot ? s.slice(0, dot) + s.slice(dot + 1) : s;
    let scale = 0 <= dot ? (s.length - dot - 1) - exp : -exp;
    let m = BigInt(digits || '0');
    if (scale < 0) { m *= 10n ** BigInt(-scale); scale = 0; }
    return norm(neg ? -m : m, scale);
  };
  const fmtDec = ([m, s]) => {
    const neg = m < 0n, d = (neg ? -m : m).toString();
    if (s === 0) return (neg ? '-' : '') + d;
    const body = d.length <= s ? '0.' + '0'.repeat(s - d.length) + d : d.slice(0, d.length - s) + '.' + d.slice(d.length - s);
    return (neg ? '-' : '') + body;
  };
  const env = {
    sal_rt_has_arith_error: () => arithErr ? 1n : 0n,
    sal_rt_live_allocations: () => BigInt(decs.size),
    sal_rt_dec_from_int: (v) => alloc([v, 0]),
    sal_rt_dec_from_u64: (v) => alloc([BigInt.asUintN(64, v), 0]),
    sal_rt_dec_from_scaled: (m, s) => (s < 0n || 28n < s || m < -MAX_COEFF || MAX_COEFF < m) ? alloc(null) : alloc([m, Number(s)]),
    sal_rt_dec_from_f64: (x) => alloc(parseF64(x)),
    sal_rt_dec_add: (a, b) => {
      const da = decs.get(a), db = decs.get(b);
      if (!da || !db) return alloc(null);
      const s = Math.max(da[1], db[1]);
      return alloc(norm(da[0] * (10n ** BigInt(s - da[1])) + db[0] * (10n ** BigInt(s - db[1])), s));
    },
    sal_rt_dec_sub: (a, b) => {
      const da = decs.get(a), db = decs.get(b);
      if (!da || !db) return alloc(null);
      const s = Math.max(da[1], db[1]);
      return alloc(norm(da[0] * (10n ** BigInt(s - da[1])) - db[0] * (10n ** BigInt(s - db[1])), s));
    },
    sal_rt_dec_mul: (a, b) => {
      const da = decs.get(a), db = decs.get(b);
      return (!da || !db) ? alloc(null) : alloc(norm(da[0] * db[0], da[1] + db[1]));
    },
    sal_rt_dec_neg: (a) => { const da = decs.get(a); return da ? alloc([-da[0], da[1]]) : alloc(null); },
    sal_rt_dec_eq: (a, b) => { const da = decs.get(a), db = decs.get(b); return (da && db && cmpVal(da, db) === 0n) ? 1n : 0n; },
    sal_rt_dec_lt: (a, b) => { const da = decs.get(a), db = decs.get(b); return (da && db && cmpVal(da, db) === -1n) ? 1n : 0n; },
    sal_rt_dec_cmp: (a, b) => { const da = decs.get(a), db = decs.get(b); return (da && db) ? cmpVal(da, db) : -2n; },
    sal_rt_dec_hash: (acc, h) => { const d = decs.get(h); if (!d) arithErr = true; return salHostDecHash(acc, d || [0n, 0]); },
    sal_rt_dec_mantissa: (h) => {
      const d = decs.get(h);
      if (!d || d[0] < I64_MIN || I64_MAX < d[0]) { arithErr = true; return 0n; }
      return d[0];
    },
    sal_rt_dec_scale: (h) => { const d = decs.get(h); return d ? BigInt(d[1]) : 0n; },
    sal_rt_dec_to_int: (h) => {
      const d = decs.get(h);
      if (!d) { arithErr = true; return 0n; }
      const q = d[0] / (10n ** BigInt(d[1]));
      if (q < I64_MIN || I64_MAX < q) { arithErr = true; return 0n; }
      return q;
    },
    sal_rt_dec_to_u64: (h) => {
      const d = decs.get(h);
      if (!d) { arithErr = true; return 0n; }
      const q = d[0] / (10n ** BigInt(d[1]));
      if (q < 0n || U64_MAX < q) { arithErr = true; return 0n; }
      return BigInt.asIntN(64, q);
    },
    sal_rt_dec_to_f64: (h) => { const d = decs.get(h); return d ? Number(fmtDec(d)) : 0.0; },
    sal_rt_dec_drop: (h) => decs.delete(h) ? 1n : 0n,
    sal_rt_dec_mark: () => BigInt(handles.length),
    sal_rt_dec_keep: (h) => { if (0n < h) keepSet.add(h); return 0n; },
    sal_rt_dec_release_from: (mark, keep) => {
      const k = new Set(keepSet); keepSet.clear();
      if (0n < keep) k.add(keep);
      const start = Number(mark);
      if (start < 0 || handles.length <= start) return 0n;
      const drained = handles.splice(start);
      let freed = 0n;
      for (const id of drained) {
        if (k.delete(id)) handles.push(id);
        else if (decs.delete(id)) freed++;
      }
      return freed;
    },
  };
  return {
    env,
    mark: () => env.sal_rt_dec_mark(),
    releaseFrom: (m) => env.sal_rt_dec_release_from(m, -1n),
    clearError: () => { arithErr = false; },
    liveAllocations: () => decs.size,
    reset: () => { nextId = 1n; arithErr = false; decs.clear(); handles.length = 0; keepSet.clear(); },
  };
}
"#;

// @sace-calls render_record_views
// @sace-calls render_result_helpers
// @sace-calls render_export
// @sace-calls is_loader_reserved
// @sace-calls refine_heap_sigs
// @sace-calls render_heap_helpers
// @sace-calls of
// @sace-calls any
/// The ES2022 `instantiateSal(bytes[, imports])` loader: SAL exports live on `loaded.exports`
/// (a null-prototype object) and, unless [`is_loader_reserved`] holds for their name, also directly on
/// `loaded`; typed record view classes are exported at top level and attached to `loaded.views`.
/// UTF-8 `String` / `Bytes` marshaling (`loaded.marshal`) is emitted only when an export needs it.
pub fn render_es_bridge(
    exports: &[ExportSig<'_>],
    mir: &MirModule,
    exported: &[&MirFunction],
    has_imports: bool,
    rodata_span: Option<(u32, u32)>,
) -> String {
    let exports = &marshal::refine_heap_sigs(exports, mir, exported)[..];
    let needs = marshal::HeapNeeds::of(exports);
    let (heap_js, marshal_suffix) = marshal::render_heap_helpers(needs);
    let views = es_views::render_record_views(mir, exported, rodata_span);
    let mut out = String::with_capacity(exports.len().saturating_mul(170) + views.code.len() + 1024);
    out.push_str("// Generated by SAL WebAssembly 1.0 backend (ES2022)\n");
    out.push_str(&views.code);
    let helpers = if has_imports {
        out.push_str(JS_DEC_HASH_HOST);
        out.push_str(JS_DECIMAL_HOST);
        out.push_str(
            "export async function instantiateSal(wasmBytes, imports = {}) {\n  \
             const bytes = wasmBytes instanceof ArrayBuffer ? new Uint8Array(wasmBytes) : wasmBytes;\n  \
             const host = createDecimalHost();\n  \
             const merged = { ...imports, env: { ...host.env, ...(imports.env || {}) } };\n  \
             const { instance } = await WebAssembly.instantiate(bytes, merged);\n  \
             const { exports } = instance;\n  \
             const callGuarded = (fn, ...a) => {\n    \
               const m = host.mark(), sp = exports.__sal_sp_get(); host.clearError();\n    \
               try { return fn(...a); } catch (err) { exports.__sal_sp_set(sp); host.releaseFrom(m); host.clearError(); throw err; }\n  \
             };\n",
        );
        ", liveAllocations: host.liveAllocations, resetRuntime: host.reset"
    } else {
        out.push_str(
            "export async function instantiateSal(wasmBytes) {\n  \
             const bytes = wasmBytes instanceof ArrayBuffer ? new Uint8Array(wasmBytes) : wasmBytes;\n  \
             const { instance } = await WebAssembly.instantiate(bytes, {});\n  \
             const { exports } = instance;\n  \
             const callGuarded = (fn, ...a) => {\n    \
               const sp = exports.__sal_sp_get();\n    \
               try { return fn(...a); } catch (err) { exports.__sal_sp_set(sp); throw err; }\n  \
             };\n",
        );
        ""
    };
    out.push_str(&render_result_helpers(rodata_span));
    out.push_str(&heap_js);
    out.push_str("  const sal = Object.assign(Object.create(null), {\n");
    for sig in exports {
        render_export(&mut out, sig);
    }
    out.push_str("  });\n");
    out.push_str(&views.map_code);
    let _ = writeln!(out, "  const loaded = {{ memory: exports.memory, exports: sal, views{helpers}{marshal_suffix} }};");
    let marshal_taken = |name: &str| needs.any() && name == marshal::MARSHAL_KEY;
    for sig in exports.iter().filter(|s| !is_loader_reserved(s.name) && !marshal_taken(s.name)) {
        let key = format!("{:?}", sig.name);
        let _ = writeln!(out, "  loaded[{key}] = sal[{key}];");
    }
    out.push_str("  return loaded;\n}\n");
    out
}

/// `name: (p0, .., [__sret]) => ...,` for one export (positional JS names: SAL parameters may
/// be JS reserved words such as `class`, or `sret`). Namespaced names (`bank::open`) are quoted
/// and `__proto__` is computed, so it stays an own property instead of setting the prototype.
// @sace-calls withheld_stub
// @sace-calls with_temps
fn render_export(out: &mut String, sig: &ExportSig<'_>) {
    let key = format!("{:?}", sig.name);
    let prop = match sig.name {
        "__proto__" => format!("[{key}]"),
        name if name.contains("::") => key.clone(),
        name => name.to_string(),
    };
    let mut arg_names = Vec::with_capacity(sig.params.len() + 1);
    let mut call_args = vec![format!("exports[{key}]")];
    for (i, &(_, pty)) in sig.params.iter().enumerate() {
        let p = format!("p{i}");
        call_args.push(match pty {
            ExportParam::Bool => format!("{p} ? 1n : 0n"),
            ExportParam::I64 => format!("BigInt({p})"),
            ExportParam::Num => format!("Number({p})"),
            ExportParam::Str => format!("strIn(tmp, {p})"),
            ExportParam::Bytes => format!("bytesIn(tmp, {p})"),
        });
        arg_names.push(p);
    }
    if matches!(sig.ret, ExportRet::Wide { .. } | ExportRet::Sret(_)) {
        arg_names.push("__sret".to_string());
    }
    let call = |extra: &str| format!("callGuarded({}{extra})", call_args.join(", "));
    let body = match sig.ret {
        ExportRet::Plain => call(""),
        ExportRet::U64 => format!("BigInt.asUintN(64, {})", call("")),
        ExportRet::U32 => format!("{} >>> 0", call("")),
        ExportRet::Bool => format!("BigInt({}) !== 0n", call("")),
        ExportRet::Wide { signed } => format!("wideRet(__sret, {signed}, (at) => {})", call(", at")),
        ExportRet::Sret(size) => call(&format!(", outPtr(__sret, {size})")),
        ExportRet::Str => format!("strOut({})", call("")),
        ExportRet::Bytes => format!("bytesOut({})", call("")),
        ExportRet::Withheld => {
            out.push_str(&marshal::withheld_stub(&prop, &key));
            return;
        }
    };
    let body = if sig.params.iter().any(|&(_, p)| matches!(p, ExportParam::Str | ExportParam::Bytes)) {
        marshal::with_temps(&body)
    } else {
        body
    };
    let _ = writeln!(out, "    {prop}: ({}) => {body},", arg_names.join(", "));
}
