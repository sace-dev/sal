//! SAL drivers for the `bytes` (`buf` / `writer` / `varint` / `bounded`), `encoding`, `hash` and
//! `utf8` halves of `wasm_stdlib_parity.rs`.

/// `bytes`: one wire record written with every writer (`bounded.sal` 24 / 48-bit and port
/// codecs included), read back field by field; `cut` drops trailing bytes to hit `Err` paths.
pub const BYTES_WRITE: &str = r#"
function bytesWire(k: Int) returns Bytes effects [alloc]
do
  var w = stdlib::bytes::writerNew()
  stdlib::bytes::writeU8(edit w, (k % 256) as UInt8)
  stdlib::bytes::writeU16Le(edit w, 513 as UInt16)
  stdlib::bytes::writeU32Be(edit w, 3735928559 as UInt32)
  stdlib::bytes::writeI64Le(edit w, 0 - k * 1234567)
  stdlib::bytes::writeVarintU64(edit w, stdlib::bytes::i64ToU64(k * 1000003))
  stdlib::bytes::writeU24Be(edit w, (k * 4099 % 16777216) as UInt32)
  stdlib::bytes::writeI24Le(edit w, (0 - k * 1021) as Int32)
  stdlib::bytes::writeU48Be(edit w, stdlib::bytes::i64ToU64(k * 99991 + 281474976000000))
  stdlib::bytes::writePort(edit w, (k * 1000 + 1) as UInt16)
  stdlib::bytes::writeLengthPrefixed(edit w, bytesFromString("hé"))
  return stdlib::bytes::writerFinish(take w)
end

function bufErr(step: Int, e: stdlib::bytes::BufError) returns Int
do
  let kind = match e
    case stdlib::bytes::UnexpectedEof
      1
    case stdlib::bytes::InvalidVarint
      2
    case stdlib::bytes::VarintOverflow
      3
    case stdlib::bytes::OutOfBounds
      4
    case stdlib::bytes::LengthTooLarge
      5
  end
  return 0 - (step * 10 + kind)
end

function mix(acc: Int, v: Int) returns Int
do
  return (acc * 31 + v % 1000000007) % 1000000007
end
"#;

/// The reader half of [`BYTES_WRITE`].
pub const BYTES_READ: &str = r#"
function bytesRead(k: Int, cut: Int) returns Int effects [alloc]
do
  let full = bytesWire(k)
  var data = bytesNew()
  for i in 0..(bytesLength(full) - cut)
    bytesPush(data, bytesGet(full, i))
  end
  var r = stdlib::bytes::readerNew(data)
  var acc = 0
  match stdlib::bytes::readU8(edit r)
    case Ok(v)
      acc = mix(acc, v as Int)
    case Err(e)
      return bufErr(1, e)
  end
  match stdlib::bytes::readU16Le(edit r)
    case Ok(v)
      acc = mix(acc, v as Int)
    case Err(e)
      return bufErr(2, e)
  end
  match stdlib::bytes::readU32Be(edit r)
    case Ok(v)
      acc = mix(acc, v as Int)
    case Err(e)
      return bufErr(3, e)
  end
  match stdlib::bytes::readI64Le(edit r)
    case Ok(v)
      acc = mix(acc, v)
    case Err(e)
      return bufErr(4, e)
  end
  match stdlib::bytes::readVarintU64(edit r)
    case Ok(v)
      acc = mix(acc, stdlib::bytes::u64ToI64(v))
    case Err(e)
      return bufErr(5, e)
  end
  match stdlib::bytes::readU24Be(edit r)
    case Ok(v)
      acc = mix(acc, v as Int)
    case Err(e)
      return bufErr(6, e)
  end
  match stdlib::bytes::readI24Le(edit r)
    case Ok(v)
      acc = mix(acc, v as Int)
    case Err(e)
      return bufErr(7, e)
  end
  match stdlib::bytes::readU48Be(edit r)
    case Ok(v)
      acc = mix(acc, stdlib::bytes::u64ToI64(v))
    case Err(e)
      return bufErr(8, e)
  end
  match stdlib::bytes::readPort(edit r)
    case Ok(v)
      acc = mix(acc, v as Int)
    case Err(e)
      return bufErr(9, e)
  end
  match stdlib::bytes::readLengthPrefixed(edit r, 16)
    case Ok(v)
      acc = mix(acc, bytesLength(v))
    case Err(e)
      return bufErr(10, e)
  end
  return acc * 100 + stdlib::bytes::remaining(r)
end
"#;

/// `encoding` + `hash` + `utf8` inputs: empty, short ASCII, multi-byte text, every byte value.
pub const CODEC_INPUT: &str = r#"
function codecInput(k: Int) returns Bytes effects [alloc]
do
  if k == 0
    return bytesNew()
  end
  if k == 1
    return bytesFromString("f")
  end
  if k == 2
    return bytesFromString("fo")
  end
  if k == 3
    return bytesFromString("foo")
  end
  if k == 4
    return stdlib::utf8::toBytes("héllo 🦀")
  end
  var all = bytesNew()
  for i in 0..256
    bytesPush(all, i as UInt8)
  end
  return all
end

function badText(k: Int) returns String
do
  if k == 0
    return "abc"
  end
  if k == 1
    return "zz"
  end
  if k == 2
    return "Zm9v="
  end
  if k == 3
    return "Zm9=Zm9v"
  end
  if k == 4
    return "Zm8="
  end
  return "Zm9"
end

function decodeErr(r: Result<Bytes, stdlib::encoding::DecodeError>) returns Int effects [alloc]
do
  return match r
    case Ok(b)
      bytesLength(b)
    case Err(e)
      let kind = match e.kind
        case stdlib::encoding::InvalidChar
          1
        case stdlib::encoding::InvalidLength
          2
        case stdlib::encoding::InvalidPadding
          3
        case stdlib::encoding::NonCanonicalBits
          4
      end
      0 - (kind * 100 + e.offset)
  end
end
"#;

/// `encoding`: hex / base64 encode, decode round trips and decode errors.
pub const ENCODING: &str = r#"
function encHex(k: Int) returns String effects [alloc]
do
  return stdlib::encoding::hexEncodeLower(codecInput(k))
end

function encB64(k: Int) returns String effects [alloc]
do
  return stdlib::encoding::base64Encode(codecInput(k))
end

function encRoundTrip(k: Int) returns Int effects [alloc]
do
  let raw = codecInput(k)
  var bits = 0
  match stdlib::encoding::hexDecode(stdlib::encoding::hexEncodeUpper(raw))
    case Ok(back)
      if back == raw
        bits = bits + 1
      end
    case Err(_)
      bits = bits + 10
  end
  match stdlib::encoding::base64Decode(stdlib::encoding::base64Encode(raw))
    case Ok(back)
      if back == raw
        bits = bits + 2
      end
    case Err(_)
      bits = bits + 20
  end
  return bits
end

function encHexErr(k: Int) returns Int effects [alloc]
do
  return decodeErr(stdlib::encoding::hexDecode(badText(k)))
end

function encB64Err(k: Int) returns Int effects [alloc]
do
  return decodeErr(stdlib::encoding::base64Decode(badText(k)))
end
"#;

/// `hash`: xxHash64 (two seeds), SipHash-2-4 (key `00..0f`), FNV-1a 64 and CRC-32.
pub const HASH: &str = r#"
function hashOf(k: Int, alg: Int) returns Int effects [alloc]
do
  let data = codecInput(k)
  if alg == 0
    return stdlib::bytes::u64ToI64(stdlib::hash::xxHash64(data, 0))
  end
  if alg == 1
    return stdlib::bytes::u64ToI64(stdlib::hash::xxHash64(data, 2654435761))
  end
  if alg == 2
    return stdlib::bytes::u64ToI64(stdlib::hash::sipHash24(506097522914230528, 1084818905618843912, data))
  end
  if alg == 3
    return stdlib::bytes::u64ToI64(stdlib::hash::fnv1a64(data))
  end
  return stdlib::hash::crc32(data) as Int
end
"#;

/// `utf8`: validation of well-formed text and of each malformed-sequence kind.
pub const UTF8: &str = r#"
function utfInput(k: Int) returns Bytes effects [alloc]
do
  if k == 0
    return stdlib::utf8::toBytes("héllo 🦀")
  end
  var b = bytesNew()
  if k == 1
    bytesPush(b, 192)
    bytesPush(b, 128)
  end
  if k == 2
    bytesPush(b, 237)
    bytesPush(b, 160)
    bytesPush(b, 128)
  end
  if k == 3
    bytesPush(b, 244)
    bytesPush(b, 144)
    bytesPush(b, 128)
    bytesPush(b, 128)
  end
  if k == 4
    bytesPush(b, 226)
    bytesPush(b, 130)
  end
  if k == 5
    bytesPush(b, 128)
  end
  if k == 6
    bytesPush(b, 226)
    bytesPush(b, 40)
    bytesPush(b, 161)
  end
  return b
end

function utfCheck(k: Int) returns Int effects [alloc]
do
  return match stdlib::utf8::validate(utfInput(k))
    case Ok(n)
      n
    case Err(e)
      let kind = match e.kind
        case stdlib::utf8::Truncated
          1
        case stdlib::utf8::InvalidLead
          2
        case stdlib::utf8::InvalidContinuation
          3
        case stdlib::utf8::Overlong
          4
        case stdlib::utf8::Surrogate
          5
        case stdlib::utf8::OutOfRange
          6
      end
      0 - (kind * 100 + e.offset)
  end
end

function utfText(k: Int) returns String effects [alloc]
do
  return match stdlib::utf8::fromBytes(utfInput(k))
    case Ok(text)
      stringConcat(text, stdlib::text::formatInt64(stdlib::utf8::codepointCount(text)))
    case Err(e)
      stringConcat("ERR@", stdlib::text::formatInt64(e.offset))
  end
end

function utfDecodeAt(k: Int, offset: Int) returns Int effects [alloc]
do
  return match stdlib::utf8::decodeAt(utfInput(k), offset)
    case Ok(c)
      (c.codepoint as Int) * 10 + c.width
    case Err(e)
      0 - e.offset - 1
  end
end
"#;
