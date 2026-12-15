//! Flagship SAL program, part 1: the pure modules (`bytes`, `utf8`, `encoding`, `hash`, `text`,
//! `json`) and the hosted `time`, `log`, `os`, `fs` and `ipc` modules. Every `flag*` check
//! returns 0 on success or a stable failure code (`1xx` bytes .. `16xx` cleanup).

/// Flagship SAL source, chunk 0.
pub const PART_0: &str = r#"function flagBytes() returns Int effects [alloc]
do
  var w = stdlib::bytes::writerNew()
  stdlib::bytes::writeU32Be(edit w, 3735928559)
  stdlib::bytes::writeVarintU64(edit w, 300)
  let data = stdlib::bytes::writerFinish(take w)
  if bytesLength(data) != 6
    return 101
  end
  var r = stdlib::bytes::readerNew(data)
  match stdlib::bytes::readU32Be(edit r)
    case Ok(v)
      if v != 3735928559
        return 102
      end
    case Err(_)
      return 103
  end
  match stdlib::bytes::readVarintU64(edit r)
    case Ok(v)
      if v != 300
        return 104
      end
    case Err(_)
      return 105
  end
  if not stdlib::bytes::isEmpty(r)
    return 106
  end
  return 0
end

function flagUtf8() returns Int effects [alloc]
do
  let raw = stdlib::utf8::toBytes("héllo 🦀")
  if bytesLength(raw) != 11
    return 201
  end
  if stdlib::utf8::codepointCount("héllo 🦀") != 7
    return 202
  end
  match stdlib::utf8::fromBytes(raw)
    case Ok(text)
      if text != "héllo 🦀"
        return 203
      end
    case Err(_)
      return 204
  end
  var bad = bytesNew()
  bytesPush(bad, 255)
  if isOk(stdlib::utf8::fromBytes(bad))
    return 205
  end
  return 0
end

function flagEncoding() returns Int effects [alloc]
do
  let raw = stdlib::utf8::toBytes("héllo 🦀")
  let token = stdlib::encoding::base64UrlEncodeNoPad(raw)
  if token != "aMOpbGxvIPCfpoA"
    return 301
  end
  match stdlib::encoding::base64UrlDecodeNoPad(token)
    case Ok(back)
      if back != raw
        return 302
      end
    case Err(_)
      return 303
  end
  if stdlib::encoding::hexEncodeLower(bytesFromString("SAL")) != "53414c"
    return 304
  end
  return 0
end

function flagHash() returns Int effects none
do
  let empty: UInt64 = 17241709254077376921
  if stdlib::hash::xxHash64String("", 0) != empty
    return 401
  end
  let check: UInt32 = 3421780262
  if stdlib::hash::crc32String("123456789") != check
    return 402
  end
  return 0
end

"#;

/// Flagship SAL source, chunk 1.
pub const PART_1: &str = r#"function flagText() returns Int effects [alloc]
do
  if stdlib::text::formatInt64(-9007199254740993) != "-9007199254740993"
    return 501
  end
  let trimmed = stdlib::text::trim("  \t-1234  ")
  if trimmed != "-1234"
    return 502
  end
  match stdlib::text::parseInt64(trimmed)
    case Ok(v)
      if v != -1234
        return 503
      end
    case Err(_)
      return 504
  end
  if isOk(stdlib::text::parseInt64("12x"))
    return 505
  end
  return 0
end

function flagJson() returns Int effects [alloc]
do
  var doc = stdlib::json::docNew()
  let obj = stdlib::json::addObject(edit doc)
  let ver = stdlib::json::addInt(edit doc, 115)
  let name = stdlib::json::addString(edit doc, "sal")
  if not stdlib::json::objectSet(edit doc, obj, stdlib::json::ObjectEntry(key: "version", valueId: ver))
    return 601
  end
  if not stdlib::json::objectSet(edit doc, obj, stdlib::json::ObjectEntry(key: "name", valueId: name))
    return 602
  end
  if not stdlib::json::setRoot(edit doc, obj)
    return 603
  end
  let text = stdlib::json::stringifyCanonical(doc)
  if text != "{\"name\":\"sal\",\"version\":115}"
    return 604
  end
  match stdlib::json::parse(text)
    case Ok(back)
      if stdlib::json::stringifyCanonical(back) != text
        return 605
      end
      match stdlib::json::objectGet(back, stdlib::json::root(back), "version")
        case Some(id)
          if stdlib::json::asInt(back, id) != Some(115)
            return 606
          end
        case None
          return 607
      end
    case Err(_)
      return 608
  end
  return 0
end

function flagTime() returns Int effects [alloc, io]
do
  let start = stdlib::time::nowMonotonic()
  if stdlib::time::durationNs(stdlib::time::elapsed(start)) < 0
    return 701
  end
  if stdlib::time::formatRfc3339Utc(946684800000) != "2000-01-01T00:00:00.000Z"
    return 702
  end
  if stdlib::time::unixTimeMs() < 1700000000000
    return 703
  end
  return 0
end

function flagLog() returns Int effects [alloc, log]
do
  let logger = stdlib::log::loggerNew(stdlib::log::Info, false)
  var fields: List<stdlib::log::LogField> = listNew()
  listPush(fields, stdlib::log::LogField(key: "app", value: "flagship"))
  stdlib::log::captureStart()
  stdlib::log::info(logger, "stdlib v1 online", fields)
  stdlib::log::debug(logger, "filtered out", fields)
  let captured = stdlib::log::captureTake()
  stdlib::log::captureStop()
  if not stdlib::text::contains(captured, "stdlib v1 online")
    return 801
  end
  if not stdlib::text::contains(captured, "app=flagship")
    return 802
  end
  if stdlib::text::contains(captured, "filtered out")
    return 803
  end
  return 0
end

"#;

/// Flagship SAL source, chunk 2.
pub const PART_2: &str = r#"function flagOs() returns Int effects [alloc, io]
do
  match stdlib::os::cwd()
    case Ok(dir)
      if not stdlib::text::startsWith(dir, "/")
        return 901
      end
    case Err(_)
      return 902
  end
  if stdlib::os::shutdownRequested()
    return 903
  end
  return 0
end

function flagFs(dir: String) returns Int effects [alloc, io]
do
  let notes = stringConcat(dir, "/notes.txt")
  if not isOk(stdlib::fs::writeTextAtomic(notes, "flagship ✓"))
    return 1001
  end
  if stdlib::fs::readText(notes) != Ok("flagship ✓")
    return 1002
  end
  match stdlib::fs::walkDir(dir, 2)
    case Ok(names)
      if listLength(names) != 1
        return 1003
      end
    case Err(_)
      return 1004
  end
  match stdlib::fs::lockFile(stringConcat(dir, "/app.lock"), stdlib::fs::LockMode::Exclusive)
    case Ok(lock)
      if not isOk(stdlib::fs::unlock(take lock))
        return 1005
      end
    case Err(_)
      return 1006
  end
  return 0
end

function flagListener(path: String) returns stdlib::ipc::UnixListener effects [io, net]
do
  match stdlib::ipc::unixBind(path)
    case Ok(listener)
      return listener
    case Err(_)
      return stdlib::ipc::UnixListener(handle: 0)
  end
end

function flagConnect(path: String) returns stdlib::ipc::UnixStream effects [io, net]
do
  match stdlib::ipc::unixConnect(path)
    case Ok(stream)
      return stream
    case Err(_)
      return stdlib::ipc::UnixStream(handle: 0)
  end
end

function flagAccept(edit listener: stdlib::ipc::UnixListener) returns stdlib::ipc::UnixStream effects [io, net]
do
  match stdlib::ipc::unixAccept(edit listener, 5000)
    case Ok(stream)
      return stream
    case Err(_)
      return stdlib::ipc::UnixStream(handle: 0)
  end
end

function flagIpc(dir: String) returns Int effects [alloc, io, net]
do
  let before = stdlib::ipc::ipcOpenCount()
  let path = stringConcat(dir, "/flagship.sock")
  var listener = flagListener(path)
  var client = flagConnect(path)
  var server = flagAccept(edit listener)
  var code = 0
  if not isOk(stdlib::ipc::unixWriteAll(edit client, bytesFromString("ping")))
    code = 1101
  end
  if code == 0 and stdlib::ipc::unixRead(edit server, 1024) != Ok(bytesFromString("ping"))
    code = 1102
  end
  if code == 0 and not isOk(stdlib::ipc::unixWriteAll(edit server, bytesFromString("pong")))
    code = 1103
  end
  if code == 0 and stdlib::ipc::unixRead(edit client, 1024) != Ok(bytesFromString("pong"))
    code = 1104
  end
  let a = stdlib::ipc::unixStreamClose(take server)
  let b = stdlib::ipc::unixStreamClose(take client)
  let c = stdlib::ipc::unixListenerClose(take listener)
  if code == 0 and not (isOk(a) and isOk(b) and isOk(c))
    code = 1105
  end
  if code == 0 and stdlib::ipc::ipcOpenCount() != before
    code = 1106
  end
  return code
end

"#;
