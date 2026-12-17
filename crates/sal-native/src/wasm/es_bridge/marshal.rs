//! Lazy UTF-8 `String` / `Bytes` marshaling for the ES2022 loader. Nothing here is emitted
//! unless an export takes or returns a plain `String` / `Bytes`, so zero-alloc modules keep a
//! byte-identical `.wasm.mjs`. Exports that exchange a `Secret<String>` / `Secret<Bytes>` are
//! withheld: the loader binds a stub that throws before any WebAssembly code runs.
//!
//! WebAssembly contract (wired by the heap runtime, `wasm/heap_str.rs`):
//! `__sal_js_str_new(len: i32) -> h` allocates an owned `len`-byte buffer, `__sal_js_str_ptr(h)` /
//! `__sal_js_str_len(h)` locate it in linear memory, and the optional `__sal_js_str_drop(h)`
//! releases it; `__sal_js_bytes_*` mirror them for `Bytes`. Arguments are borrowed by the callee
//! (the loader drops its temporaries after the call, trap or not); results are owned by the
//! caller (the loader copies them out, then drops the handle).

use super::{ExportParam, ExportRet, ExportSig};
use sal_mir::mir::{MirFunction, MirModule, MirType};

/// Loader key holding the frozen `{ readString, writeString, readBytes, writeBytes }` helpers;
/// reserved (reachable only as `loaded.exports[name]`) only when the helpers exist.
pub(super) const MARSHAL_KEY: &str = "marshal";

/// Which marshaling blocks a loader needs.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(super) struct HeapNeeds {
    pub strings: bool,
    pub bytes: bool,
}

impl HeapNeeds {
    pub(super) fn of(sigs: &[ExportSig<'_>]) -> Self {
        let mut needs = Self::default();
        for sig in sigs.iter().filter(|s| s.ret != ExportRet::Withheld) {
            let mut params = sig.params.iter().map(|&(_, p)| p);
            needs.strings |= sig.ret == ExportRet::Str || params.clone().any(|p| p == ExportParam::Str);
            needs.bytes |= sig.ret == ExportRet::Bytes || params.any(|p| p == ExportParam::Bytes);
        }
        needs
    }

    pub(super) fn any(self) -> bool {
        self.strings || self.bytes
    }
}

/// `true` for a `String` handle, `false` for `Bytes`, `None` for anything else.
fn heap_kind(ty: &MirType) -> Option<bool> {
    match ty {
        MirType::String => Some(true),
        MirType::Bytes => Some(false),
        _ => None,
    }
}

// @sace-calls heap_kind
/// Rewrites `sigs` (one per `exported` function, as `export_sigs` builds them) so plain `String`
/// / `Bytes` parameters and results marshal through UTF-8 / byte copies, and every export that
/// exchanges a secret heap value becomes [`ExportRet::Withheld`]. Idempotent.
pub(super) fn refine_heap_sigs<'a>(sigs: &[ExportSig<'a>], mir: &MirModule, exported: &[&MirFunction]) -> Vec<ExportSig<'a>> {
    sigs.iter()
        .map(|sig| {
            let mut out = ExportSig { name: sig.name, params: sig.params.clone(), ret: sig.ret };
            let Some(f) = exported.iter().find(|f| f.name == sig.name) else {
                return out;
            };
            let mut withheld = false;
            for (slot, p) in out.params.iter_mut().zip(&f.params) {
                if let Some(is_str) = heap_kind(&p.ty) {
                    withheld |= mir.scrubs.place_qual(&f.name, &p.name, &[]).has_secret();
                    slot.1 = if is_str { ExportParam::Str } else { ExportParam::Bytes };
                }
            }
            if let Some(is_str) = heap_kind(&f.ret) {
                withheld |= mir.scrubs.ret_qual(&f.name).has_secret();
                out.ret = if is_str { ExportRet::Str } else { ExportRet::Bytes };
            }
            if withheld || sig.ret == ExportRet::Withheld {
                out.ret = ExportRet::Withheld;
            }
            out
        })
        .collect()
}

/// `prop: () => { throw ... },` for an export withheld from JS (its name is the only thing said).
pub(super) fn withheld_stub(prop: &str, key: &str) -> String {
    format!(
        "    {prop}: () => {{ throw new globalThis.TypeError('SAL export ' + {key} + \
         ' exchanges a Secret<String> / Secret<Bytes> value and is not callable from JS'); }},\n"
    )
}

/// Wraps an export body that marshals heap arguments: temporaries are dropped (and `$sp`
/// rewound) whether the call returns, traps, or a later argument fails to marshal.
pub(super) fn with_temps(body: &str) -> String {
    format!(
        "{{ const tmp = [], sp = exports.__sal_sp_get(); \
         try {{ return {body}; }} catch (err) {{ exports.__sal_sp_set(sp); throw err; }} \
         finally {{ dropTemps(tmp); }} }}"
    )
}

/// Every intrinsic is captured from `globalThis` once at instantiation, so later shadowing of
/// `TextDecoder`, `Uint8Array`, `Reflect` or their prototypes cannot intercept marshaled data.
const JS_HEAP_COMMON: &str = "  const salU8 = globalThis.Uint8Array, salNum = globalThis.Number, salApply = globalThis.Reflect.apply;
  const salTypeError = globalThis.TypeError, salRangeError = globalThis.RangeError;
  const salIsSafe = salNum.isSafeInteger, salU8Set = salU8.prototype.set;
  const salHeapFn = (name) => {
    const f = exports[name];
    if (typeof f !== 'function') throw new salTypeError('SAL heap bridge needs the WebAssembly export ' + name);
    return f;
  };
  const salSpan = (ptrFn, lenFn, h) => {
    const at = salNum(ptrFn(h)), len = salNum(lenFn(h)), mem = exports.memory.buffer;
    if (!salIsSafe(at) || !salIsSafe(len) || at < 0 || len < 0 || (at === 0 && 0 < len) || mem.byteLength < at + len)
      throw new salRangeError('SAL heap handle ' + h + ' does not address linear memory');
    return new salU8(mem, at, len);
  };
  const salFill = (newFn, ptrFn, lenFn, dropFn, src) => {
    const h = newFn(src.length);
    try {
      const dst = salSpan(ptrFn, lenFn, h);
      if (dst.length !== src.length) throw new salRangeError('SAL heap allocation holds ' + dst.length + ' bytes, wanted ' + src.length);
      salApply(salU8Set, dst, [src]);
      return h;
    } catch (err) { dropFn(h); throw err; }
  };
  const salNoDrop = () => {};
  const salDropFn = (name) => typeof exports[name] === 'function' ? exports[name] : salNoDrop;
  const dropTemps = (tmp) => { for (let i = tmp.length - 1; 0 <= i; i--) tmp[i][0](tmp[i][1]); };
";

const JS_HEAP_STRINGS: &str = "  const strNew = salHeapFn('__sal_js_str_new'), strPtr = salHeapFn('__sal_js_str_ptr');
  const strLen = salHeapFn('__sal_js_str_len'), strDrop = salDropFn('__sal_js_str_drop');
  const salUtf8Dec = new globalThis.TextDecoder('utf-8', { fatal: true, ignoreBOM: true }), salUtf8Enc = new globalThis.TextEncoder();
  const salDecode = globalThis.TextDecoder.prototype.decode, salEncode = globalThis.TextEncoder.prototype.encode;
  const salWellFormed = globalThis.String.prototype.isWellFormed;
  /** SAL `String` handle `h` decoded as strict UTF-8 (malformed bytes throw a `TypeError`). */
  const readString = (h) => salApply(salDecode, salUtf8Dec, [salSpan(strPtr, strLen, h)]);
  /** Copies well-formed JS string `s` into a fresh SAL `String`; the caller owns the handle. */
  const writeString = (s) => {
    if (typeof s !== 'string') throw new salTypeError('SAL String argument must be a JS string, got ' + typeof s);
    const enc = salApply(salEncode, salUtf8Enc, [s]);
    const ok = salWellFormed === undefined ? salApply(salDecode, salUtf8Dec, [enc]) === s : salApply(salWellFormed, s, []);
    if (!ok) throw new salTypeError('SAL String argument contains a lone UTF-16 surrogate');
    return salFill(strNew, strPtr, strLen, strDrop, enc);
  };
  const strIn = (tmp, s) => { const h = writeString(s); tmp.push([strDrop, h]); return h; };
  const strOut = (h) => { try { return readString(h); } finally { strDrop(h); } };
";

const JS_HEAP_BYTES: &str = "  const bytesNew = salHeapFn('__sal_js_bytes_new'), bytesPtr = salHeapFn('__sal_js_bytes_ptr');
  const bytesLen = salHeapFn('__sal_js_bytes_len'), bytesDrop = salDropFn('__sal_js_bytes_drop');
  /** A fresh `Uint8Array` copy of SAL `Bytes` handle `h` (never a live view of linear memory). */
  const readBytes = (h) => new salU8(salSpan(bytesPtr, bytesLen, h));
  /** Copies `Uint8Array` `b` into a fresh SAL `Bytes`; the caller owns the handle. */
  const writeBytes = (b) => {
    if (!(b instanceof salU8)) throw new salTypeError('SAL Bytes argument must be a Uint8Array');
    return salFill(bytesNew, bytesPtr, bytesLen, bytesDrop, b);
  };
  const bytesIn = (tmp, b) => { const h = writeBytes(b); tmp.push([bytesDrop, h]); return h; };
  const bytesOut = (h) => { try { return readBytes(h); } finally { bytesDrop(h); } };
";

/// The marshaling helpers `needs` asks for (empty when it asks for none), and the matching
/// `, marshal: ...` suffix for the `loaded` object literal.
pub(super) fn render_heap_helpers(needs: HeapNeeds) -> (String, String) {
    if !needs.any() {
        return (String::new(), String::new());
    }
    let mut code = String::from(JS_HEAP_COMMON);
    let mut names: Vec<&str> = Vec::with_capacity(4);
    if needs.strings {
        code.push_str(JS_HEAP_STRINGS);
        names.extend(["readString", "writeString"]);
    }
    if needs.bytes {
        code.push_str(JS_HEAP_BYTES);
        names.extend(["readBytes", "writeBytes"]);
    }
    let suffix = format!(
        ", {MARSHAL_KEY}: Object.freeze(Object.assign(Object.create(null), {{ {} }}))",
        names.join(", ")
    );
    (code, suffix)
}
