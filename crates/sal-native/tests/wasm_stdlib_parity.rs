//! Pure-SAL stdlib on WASM: the real `stdlib/{bytes,utf8,encoding,hash,text,json}` sources (every
//! library file; `tests*.sal` and the `leak.sal` FFI probes left out) compile with the Cranelift
//! JIT and the WASM 1.0 linear-memory heap, and every driver below returns the same `Int`,
//! `String` or `Bytes` on both (Node.js runs the WASM half; without it only the JIT runs).
//!
//! The drivers pick their input by index `k`, so each call covers one parse, format, codec or
//! hash case: JSON documents (nested objects / arrays, escapes, surrogate pairs, big numbers,
//! every malformed-input error kind), `text` parse / format / trim / split / replace / search,
//! `bytes` writer / reader / varint and the `bounded.sal` 24 / 48-bit and port codecs, UTF-8
//! validation errors, hex / base64 and the xxHash64 / SipHash-2-4 / FNV-1a / CRC-32 digests.

mod common;

#[path = "wasm_stdlib_parity/codecs.rs"]
mod codecs;

use common::wasm_parity::JitWasmPair;
use std::fs;
use std::path::{Path, PathBuf};

/// The pure namespaces, in dependency order (json uses text / bytes / utf8, text uses encoding).
const NAMESPACES: [&str; 6] = ["bytes", "utf8", "encoding", "hash", "text", "json"];

/// Every library `.sal` file of `stdlib/<ns>`, sorted: `tests*.sal` and the `leak.sal`
/// allocation probes (they declare `sal_rt_live_allocations`) are not library code.
fn library_files(ns: &str) -> Vec<PathBuf> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../stdlib").join(ns);
    let entries = fs::read_dir(&dir).unwrap_or_else(|e| panic!("read {}: {e}", dir.display()));
    let mut files: Vec<PathBuf> = entries
        .map(|e| e.unwrap_or_else(|err| panic!("dir entry: {err}")).path())
        .filter(|p| p.extension().is_some_and(|x| x == "sal"))
        .filter(|p| p.file_stem().and_then(|s| s.to_str()).is_some_and(|s| !s.starts_with("tests") && s != "leak"))
        .collect();
    files.sort();
    assert!(!files.is_empty(), "stdlib/{ns} has no library files");
    files
}

/// The six pure stdlib namespaces plus `driver`, compiled for the JIT and WASM.
fn stdlib_pair(driver: &str) -> JitWasmPair {
    let mut src = String::new();
    for ns in NAMESPACES {
        for file in library_files(ns) {
            src.push_str(&fs::read_to_string(&file).unwrap_or_else(|e| panic!("read {}: {e}", file.display())));
            src.push('\n');
        }
    }
    src.push_str(driver);
    let module = sal_core::parse_module(&src).unwrap_or_else(|e| panic!("parse: {e}"));
    if let Err(e) = sal_core::check_module(&module) {
        panic!("check: {e:?}");
    }
    JitWasmPair::new(&src)
}

/// JSON: `parse` + `stringifyCanonical` / `stringify`, or `ERR <kind> <offset> <line> <col>`.
const JSON_DRIVER: &str = r#"
function jsonInput(k: Int) returns String effects [alloc]
do
  if k == 0
    return "{\"b\": [1, -0, 2.5e3, true, false, null], \"a\": {\"z\": \"xé\\n\\\"q\\\"\", \"y\": []}}"
  end
  if k == 1
    return " [ {\"k\": {\"k\": {\"k\": [[[]]]}}}, \"\\ud83e\\udd80\", \"\\u0041\\t\\/\" ] "
  end
  if k == 2
    return "[9223372036854775807, -9223372036854775808, 9223372036854775808, 1e400, 0.000001]"
  end
  if k == 3
    return "{\"dup\": 1, \"dup\": 2, \"\": {}, \"emoji🦀\": \"🦀\"}"
  end
  if k == 4
    return "[1, 2"
  end
  if k == 5
    return "[\n  1,\n  x]"
  end
  if k == 6
    return "\"\\q\""
  end
  if k == 7
    return "\"\\uD800x\""
  end
  if k == 8
    return "01"
  end
  if k == 9
    return "[] []"
  end
  if k == 10
    return "\"a\tb\""
  end
  var deep = ""
  for i in 0..200
    deep = stringConcat(deep, "[")
  end
  return deep
end

function jsonErrKind(kind: stdlib::json::JsonErrorKind) returns Int
do
  return match kind
    case stdlib::json::UnexpectedEof
      1
    case stdlib::json::UnexpectedChar
      2
    case stdlib::json::InvalidEscape
      3
    case stdlib::json::InvalidUnicode
      4
    case stdlib::json::InvalidNumber
      5
    case stdlib::json::MaxDepthExceeded
      6
    case stdlib::json::TrailingData
      7
    case stdlib::json::UnescapedControl
      8
  end
end

function jsonOut(k: Int, canonical: Bool) returns String effects [alloc]
do
  match stdlib::json::parse(jsonInput(k))
    case Ok(doc)
      if canonical
        return stdlib::json::stringifyCanonical(doc)
      end
      return stdlib::json::stringify(doc)
    case Err(e)
      let head = stringConcat("ERR ", stdlib::text::formatInt64(jsonErrKind(e.kind)))
      let at = stringConcat(stdlib::text::formatInt64(e.offset), stringConcat(" ", stdlib::text::formatInt64(e.line)))
      return stringConcat(head, stringConcat(" ", stringConcat(at, stringConcat(" ", stdlib::text::formatInt64(e.col)))))
  end
end

function jsonCanon(k: Int) returns String effects [alloc]
do
  return jsonOut(k, true)
end

function jsonCompact(k: Int) returns String effects [alloc]
do
  return jsonOut(k, false)
end

function jsonWalk(k: Int) returns Int effects [alloc]
do
  match stdlib::json::parse(jsonInput(k))
    case Ok(doc)
      let r = stdlib::json::root(doc)
      let n = stdlib::json::nodeCount(doc) * 1000
      return match stdlib::json::objectLen(doc, r)
        case Some(len)
          n + len * 10 + 1
        case None
          n + unwrapOr(stdlib::json::arrayLen(doc, r), -1) * 10 + 2
      end
    case Err(e)
      return 0 - e.offset
  end
end
"#;

#[test]
fn stdlib_json_parse_and_stringify_match_jit() {
    let pair = stdlib_pair(JSON_DRIVER);
    for k in 0..12 {
        let canon = pair.assert_str_eq("jsonCanon", &[k]);
        let compact = pair.assert_str_eq("jsonCompact", &[k]);
        pair.assert_i64_eq("jsonWalk", &[k]);
        eprintln!("json[{k}] canon={canon} compact={compact}");
    }
    assert_eq!(pair.assert_str_eq("jsonCanon", &[0]), r#"{"a":{"y":[],"z":"xé\n\"q\""},"b":[1,0,2.5e3,true,false,null]}"#);
    assert_eq!(pair.assert_str_eq("jsonCompact", &[3]), r#"{"dup":2,"":{},"emoji🦀":"🦀"}"#);
    assert_eq!(pair.assert_str_eq("jsonCanon", &[4]), "ERR 1 5 1 6");
    assert_eq!(pair.assert_str_eq("jsonCanon", &[5]), "ERR 2 9 3 3");
    for (k, kind) in [(6, "ERR 3"), (8, "ERR 5"), (9, "ERR 7"), (10, "ERR 8"), (11, "ERR 6")] {
        assert!(pair.assert_str_eq("jsonCanon", &[k]).starts_with(kind), "json[{k}] is {kind}");
    }
}

/// `text`: parse / format / trim / split + join / replace / search.
const TEXT_DRIVER: &str = r#"
function textInput(k: Int) returns String effects [alloc]
do
  if k == 0
    return "  -9223372036854775808  "
  end
  if k == 1
    return "9223372036854775808"
  end
  if k == 2
    return "+42"
  end
  if k == 3
    return ""
  end
  if k == 4
    return "\t a,b,,cé,🦀 \n"
  end
  return "12x"
end

function textParse(k: Int) returns Int effects [alloc]
do
  match stdlib::text::parseInt64(stdlib::text::trim(textInput(k)))
    case Ok(v)
      return v
    case Err(e)
      let kind = match e.kind
        case stdlib::text::Empty
          1
        case stdlib::text::InvalidChar
          2
        case stdlib::text::Overflow
          3
        case stdlib::text::InvalidFormat
          4
      end
      return 0 - (kind * 1000 + e.offset)
  end
end

function textFormat(k: Int) returns String effects [alloc]
do
  let v: Int64 = k * 7919 - 40000
  let hex = stdlib::text::formatHexLower(stdlib::bytes::i64ToU64(v))
  return stringConcat(stdlib::text::formatInt64(v), stringConcat("/", hex))
end

function textTransform(k: Int) returns String effects [alloc]
do
  let s = textInput(k)
  let parts = stdlib::text::split(stdlib::text::trim(s), ",")
  let joined = stdlib::text::join(parts, "|")
  let swapped = stdlib::text::replace(joined, "|", " <> ")
  return stringConcat(stdlib::text::toAsciiUpper(swapped), stdlib::text::formatInt64(listLength(parts)))
end

function textSearch(k: Int) returns Int effects [alloc]
do
  let s = textInput(k)
  var bits = 0
  if stdlib::text::startsWith(s, "  ")
    bits = bits + 1
  end
  if stdlib::text::contains(s, ",")
    bits = bits + 2
  end
  if stdlib::text::endsWith(s, "\n")
    bits = bits + 4
  end
  return bits + 10 * unwrapOr(stdlib::text::indexOf(s, "c"), -1) + 1000 * stdlib::text::compare(s, "+")
end
"#;

#[test]
fn stdlib_text_parse_format_and_transforms_match_jit() {
    let pair = stdlib_pair(TEXT_DRIVER);
    for k in 0..6 {
        let parsed = pair.assert_i64_eq("textParse", &[k]);
        let formatted = pair.assert_str_eq("textFormat", &[k]);
        let split = pair.assert_str_eq("textTransform", &[k]);
        let search = pair.assert_i64_eq("textSearch", &[k]);
        eprintln!("text[{k}] parse={parsed} format={formatted} split={split:?} search={search}");
    }
    assert_eq!(pair.assert_i64_eq("textParse", &[0]), i64::MIN);
    assert_eq!(pair.assert_str_eq("textFormat", &[0]), "-40000/ffffffffffff63c0");
    assert_eq!(pair.assert_str_eq("textTransform", &[4]), "A <> B <>  <> Cé <> \u{1f980}5");
}

#[test]
fn stdlib_bytes_writer_reader_varint_and_bounded_match_jit() {
    let pair = stdlib_pair(&[codecs::BYTES_WRITE, codecs::BYTES_READ].concat());
    for k in 0..5 {
        let wire = pair.assert_bytes_eq("bytesWire", &[k]);
        assert_eq!(pair.assert_i64_eq("bytesRead", &[k, 0]) % 100, 0, "bytes[{k}] reads back to the end");
        for cut in [1, 3, 6, 9, 13, 17] {
            pair.assert_i64_eq("bytesRead", &[k, cut]);
        }
        eprintln!("bytes[{k}] wire={wire:02x?}");
    }
    let wire = pair.assert_bytes_eq("bytesWire", &[1]);
    assert_eq!(wire[..7], [1, 1, 2, 0xDE, 0xAD, 0xBE, 0xEF]);
    assert_eq!(pair.assert_i64_eq("bytesRead", &[1, 1]), -101, "truncated length-prefixed payload");
}

#[test]
fn stdlib_encoding_and_hash_match_jit() {
    let pair = stdlib_pair(&[codecs::CODEC_INPUT, codecs::ENCODING, codecs::HASH].concat());
    for k in 0..6 {
        let hex = pair.assert_str_eq("encHex", &[k]);
        let b64 = pair.assert_str_eq("encB64", &[k]);
        assert_eq!(pair.assert_i64_eq("encRoundTrip", &[k]), 3, "encoding[{k}] round-trips");
        let errs = [pair.assert_i64_eq("encHexErr", &[k]), pair.assert_i64_eq("encB64Err", &[k])];
        let hashes: Vec<i64> = (0..5).map(|alg| pair.assert_i64_eq("hashOf", &[k, alg])).collect();
        eprintln!("codec[{k}] hex={hex} b64={b64} errs={errs:?} hashes={hashes:x?}");
    }
    assert_eq!(pair.assert_str_eq("encHex", &[3]), "666f6f");
    assert_eq!(pair.assert_str_eq("encB64", &[4]), "aMOpbGxvIPCfpoA=");
    #[allow(clippy::cast_possible_wrap)] // Reference digests are `UInt64` bit patterns.
    let empty = [0xEF46_DB37_51D8_E999_u64 as i64, 0x726F_DB47_DD0E_0E31_u64 as i64, 0xCBF2_9CE4_8422_2325_u64 as i64];
    assert_eq!([0, 2, 3].map(|alg| pair.assert_i64_eq("hashOf", &[0, alg])), empty);
    assert_eq!(pair.assert_i64_eq("hashOf", &[3, 4]), 0x8C73_6521);
}

#[test]
fn stdlib_utf8_validation_matches_jit() {
    let pair = stdlib_pair(&[codecs::UTF8].concat());
    for k in 0..7 {
        let checked = pair.assert_i64_eq("utfCheck", &[k]);
        let text = pair.assert_str_eq("utfText", &[k]);
        let decoded: Vec<i64> = (0..3).map(|at| pair.assert_i64_eq("utfDecodeAt", &[k, at])).collect();
        eprintln!("utf8[{k}] check={checked} text={text:?} decode={decoded:?}");
    }
    assert_eq!(pair.assert_i64_eq("utfCheck", &[0]), 7, "`validate` counts code points");
    assert_eq!(pair.assert_str_eq("utfText", &[0]), "h\u{e9}llo \u{1f980}7");
    assert_eq!(pair.assert_i64_eq("utfDecodeAt", &[0, 1]), 0xE9 * 10 + 2);
}
