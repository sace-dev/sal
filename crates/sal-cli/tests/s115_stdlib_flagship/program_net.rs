//! Flagship SAL program, part 2: `proc`, `crypto` + `crypto::compat`, `sqlite`, the PQ-TLS `http`
//! loopback, and `flagshipMain` (42 when all 15 namespaces pass, else the first failure code).

/// Flagship SAL source, chunk 3.
pub const PART_3: &str = r#"function flagProc() returns Int effects [alloc, io]
do
  var args: List<String> = listNew()
  listPush(args, "-c")
  listPush(args, "printf sal-ok")
  match stdlib::proc::runCapture(stdlib::proc::ProcessRunSpec(program: "/bin/sh", args: args, stdinData: bytesNew(), timeoutMs: 10000))
    case Ok(out)
      if out.exitCode != 0
        return 1201
      end
      if out.stdout != bytesFromString("sal-ok")
        return 1202
      end
    case Err(_)
      return 1203
  end
  return 0
end

function flagHex(data: Bytes) returns String effects [alloc]
do
  return stdlib::encoding::hexEncodeLower(data)
end

function flagSign() returns Int effects [alloc]
do
  let algorithm = stdlib::crypto::SigAlg::MlDsa65
  let payload = bytesFromString("release 1.1.5")
  let context = bytesFromString("sal.release")
  match stdlib::crypto::sigKeygen(algorithm)
    case Ok(keyPair)
      match stdlib::crypto::signEnvelope(keyPair.secretKey, stdlib::crypto::SignRequest(algorithm: algorithm, keyId: 7, payload: payload, context: context))
        case Ok(envelope)
          if stdlib::crypto::verifyEnvelope(stdlib::crypto::VerifyEnvelopeRequest(algorithm: algorithm, publicKey: keyPair.publicKey, envelope: envelope, context: context)) != Ok(true)
            return 1302
          end
          if stdlib::crypto::verifyEnvelope(stdlib::crypto::VerifyEnvelopeRequest(algorithm: algorithm, publicKey: keyPair.publicKey, envelope: envelope, context: bytesFromString("sal.debug"))) != Ok(false)
            return 1303
          end
        case Err(_)
          return 1304
      end
    case Err(_)
      return 1305
  end
  return 0
end

function flagRing() returns stdlib::crypto::KeyRing effects [alloc]
do
  match stdlib::crypto::keyringNew(stdlib::crypto::CryptoPolicy::PostQuantumStrict, stdlib::crypto::AeadAlg::ChaCha20Poly1305)
    case Ok(ring)
      return ring
    case Err(_)
      return stdlib::crypto::KeyRing(handle: 0)
  end
end

function flagSeal(edit ring: stdlib::crypto::KeyRing, text: String, context: Bytes) returns Result<stdlib::crypto::SealedEnvelope, stdlib::crypto::CryptoError> effects [alloc]
do
  match stdlib::crypto::nonceNew()
    case Ok(nonce)
      return stdlib::crypto::keyringSeal(edit ring, take nonce, stdlib::crypto::SealInput(plaintext: bytesFromString(text), context: context))
    case Err(e)
      return Err(e)
  end
end

function flagKeyring() returns Int effects [alloc]
do
  let tenant = bytesFromString("tenant-a")
  var ring = flagRing()
  var code = 0
  match flagSeal(edit ring, "ledger row 1", tenant)
    case Ok(env)
      if stdlib::crypto::keyringRotate(edit ring) != Ok(2)
        code = 1311
      end
      if code == 0 and stdlib::crypto::keyringOpen(edit ring, env, tenant) != Ok(bytesFromString("ledger row 1"))
        code = 1312
      end
      if code == 0 and not isOk(stdlib::crypto::keyringRevoke(edit ring, 1))
        code = 1313
      end
      if code == 0 and stdlib::crypto::keyringOpen(edit ring, env, tenant) != Err(stdlib::crypto::CryptoError::RevokedKey)
        code = 1314
      end
    case Err(_)
      code = 1315
  end
  if not isOk(stdlib::crypto::keyringClose(take ring))
    return 1316
  end
  return code
end

"#;

/// Flagship SAL source, chunk 4.
pub const PART_4: &str = r#"function flagCrypto() returns Int effects [alloc]
do
  match stdlib::crypto::blake3(bytesFromString("abc"))
    case Ok(digest)
      if flagHex(digest) != "6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85"
        return 1301
      end
    case Err(_)
      return 1306
  end
  let signed = flagSign()
  if signed != 0
    return signed
  end
  let ring = flagKeyring()
  if ring != 0
    return ring
  end
  match stdlib::crypto::compat::sha256(stdlib::crypto::CryptoPolicy::PostQuantumStrict, bytesFromString("abc"))
    case Ok(_)
      return 1321
    case Err(e)
      if e != stdlib::crypto::CryptoError::PolicyRejected
        return 1322
      end
  end
  if stdlib::crypto::cryptoOpenCount() != 0
    return 1323
  end
  return 0
end

function flagConn(take r: Result<stdlib::sqlite::Connection, stdlib::sqlite::SqlError>) returns stdlib::sqlite::Connection effects none
do
  match r
    case Ok(c)
      return c
    case Err(_)
      return stdlib::sqlite::Connection(handle: 0)
  end
end

function flagTx(take r: Result<stdlib::sqlite::Transaction, stdlib::sqlite::SqlError>) returns stdlib::sqlite::Transaction effects none
do
  match r
    case Ok(t)
      return t
    case Err(_)
      return stdlib::sqlite::Transaction(handle: 0)
  end
end

function flagSqlite(dir: String) returns Int effects [alloc, io]
do
  let before = stdlib::sqlite::openCount()
  let noParams: List<stdlib::sqlite::SqlValue> = listNew()
  let r0 = stdlib::sqlite::open(stringConcat(dir, "/app.db"))
  var conn = flagConn(take r0)
  var code = 0
  if stdlib::sqlite::execSimple(edit conn, "CREATE TABLE kv (k TEXT PRIMARY KEY, v INTEGER)") != Ok(0)
    code = 1401
  end
  let r1 = stdlib::sqlite::begin(edit conn)
  var keep = flagTx(take r1)
  if code == 0 and stdlib::sqlite::txExec(edit keep, "INSERT INTO kv VALUES ('kept', 1)", noParams) != Ok(1)
    code = 1402
  end
  let committed = stdlib::sqlite::commit(take keep)
  if code == 0 and not isOk(committed)
    code = 1403
  end
  let r2 = stdlib::sqlite::begin(edit conn)
  var undo = flagTx(take r2)
  if code == 0 and stdlib::sqlite::txExec(edit undo, "INSERT INTO kv VALUES ('dropped', 2)", noParams) != Ok(1)
    code = 1404
  end
  let reverted = stdlib::sqlite::rollback(take undo)
  if code == 0 and not isOk(reverted)
    code = 1405
  end
  match stdlib::sqlite::query(edit conn, "SELECT k, v FROM kv ORDER BY k", noParams)
    case Ok(t)
      if code == 0 and stdlib::sqlite::rowCount(t) != 1
        code = 1406
      end
      match stdlib::sqlite::cellAt(t, 0, 0)
        case Ok(cell)
          if code == 0 and stdlib::sqlite::asText(cell) != Ok("kept")
            code = 1407
          end
        case Err(_)
          code = 1411
      end
    case Err(_)
      code = 1408
  end
  if not isOk(stdlib::sqlite::close(take conn))
    return 1409
  end
  if code == 0 and stdlib::sqlite::openCount() != before
    code = 1410
  end
  return code
end

function flagCaPem() returns String effects none
do
  return "-----BEGIN CERTIFICATE-----\nMIIBLjCB4aADAgECAgEBMAUGAytlcDAeMRwwGgYDVQQDDBNTQUwgVGVzdCBFZDI1\nNTE5IENBMCAXDTI2MTIxNTE1Mjg0NVoYDzIwOTkxMDEzMTUyODQ1WjAeMRwwGgYD\nVQQDDBNTQUwgVGVzdCBFZDI1NTE5IENBMCowBQYDK2VwAyEAp/2ZUeWcps1f2Jro\nHjSJjh01QtllbpMgbbFhsbnrzPGjQjBAMA8GA1UdEwEB/wQFMAMBAf8wDgYDVR0P\nAQH/BAQDAgEGMB0GA1UdDgQWBBTRH8hCZs4z+nVrFAhi11JJUbLfCzAFBgMrZXAD\nQQCsd0AsUHnkKMV/ioRze6DVFEzJ3rgcQFmTxQ1snn3+3v8FeoqolKSNjoIrL/2h\n2JNs80uCNtp7PYbOidBH+uMF\n-----END CERTIFICATE-----\n"
end

"#;

/// Flagship SAL source, chunk 5.
pub const PART_5: &str = r#"function flagCertPem() returns String effects none
do
  return "-----BEGIN CERTIFICATE-----\nMIIBdjCCASigAwIBAgIBAjAFBgMrZXAwHjEcMBoGA1UEAwwTU0FMIFRlc3QgRWQy\nNTUxOSBDQTAgFw0yNjEyMTUxNTI4NDVaGA8yMDk5MTAxMzE1Mjg0NVowFDESMBAG\nA1UEAwwJbG9jYWxob3N0MCowBQYDK2VwAyEAf0VeMsVRp7+UBqAvTxvEO2JbjTT3\nyB7lsigUnzkBPsmjgZIwgY8wDAYDVR0TAQH/BAIwADAOBgNVHQ8BAf8EBAMCB4Aw\nEwYDVR0lBAwwCgYIKwYBBQUHAwEwGgYDVR0RBBMwEYIJbG9jYWxob3N0hwR/AAAB\nMB0GA1UdDgQWBBQJ5mHRHF4z8YpUgsPT7Q/HgrRICDAfBgNVHSMEGDAWgBTRH8hC\nZs4z+nVrFAhi11JJUbLfCzAFBgMrZXADQQDsYgQUw7vbRAOiwTs3ac7pd9oJKkqT\nH7zHfiOmd1V7TldYcMbliaBGymPnbWZQVasD9PjJkeO8RykUvLQs9l4L\n-----END CERTIFICATE-----\n"
end

function flagKeyPem() returns String effects none
do
  return "-----BEGIN PRIVATE KEY-----\nMC4CAQAwBQYDK2VwBCIEICDfJtST+Z5s/VXGAhbONS1cRY7WiG/u5lmR+SIxk5Hc\n-----END PRIVATE KEY-----\n"
end

function flagServer() returns stdlib::http::HttpServer effects [io, net]
do
  match stdlib::http::serverBindTls(stdlib::http::TlsServerConfig(address: "127.0.0.1:0", certPem: flagCertPem(), keyPem: flagKeyPem(), policy: stdlib::http::TlsPolicy::PostQuantumStrict))
    case Ok(server)
      return server
    case Err(_)
      return stdlib::http::HttpServer(handle: 0)
  end
end

function flagNoTls() returns stdlib::http::TlsInfo effects none
do
  return stdlib::http::TlsInfo(isTls: false, isPostQuantum: false, negotiatedGroup: "", cipherSuite: "")
end

function flagPending(url: String) returns stdlib::http::PendingRequest effects [alloc, io, net]
do
  let cfg = stdlib::http::HttpClientConfig(policy: stdlib::http::TlsPolicy::PostQuantumStrict, timeoutMs: 10000, maxBodyBytes: 65536, customCaPem: flagCaPem())
  let headers: List<stdlib::http::Header> = listNew()
  match stdlib::http::requestStart(cfg, stdlib::http::HttpRequestSpec(method: "GET", url: url, headers: headers, body: bytesNew()))
    case Ok(pending)
      return pending
    case Err(_)
      return stdlib::http::PendingRequest(handle: 0)
  end
end

function flagExchange(edit server: stdlib::http::HttpServer) returns stdlib::http::HttpExchange effects [alloc, io, net]
do
  match stdlib::http::serverAccept(edit server, 10000)
    case Ok(ex)
      return ex
    case Err(_)
      let noHeaders: List<stdlib::http::Header> = listNew()
      return stdlib::http::HttpExchange(handle: 0, method: "", path: "", headers: noHeaders, body: bytesNew(), tls: flagNoTls())
  end
end

function flagHttp() returns Int effects [alloc, io, net]
do
  let before = stdlib::http::openCount()
  var server = flagServer()
  let port = match stdlib::http::serverPort(edit server)
    case Ok(p)
      p
    case Err(_)
      0
  end
  let url = stringConcat(stringConcat("https://127.0.0.1:", stdlib::text::formatInt64(port)), "/flagship")
  let pending = flagPending(url)
  let ex = flagExchange(edit server)
  var code = 0
  if ex.path != "/flagship" or not ex.tls.isPostQuantum
    code = 1501
  end
  let noHeaders: List<stdlib::http::Header> = listNew()
  let sent = stdlib::http::respond(take ex, stdlib::http::HttpReply(status: 200, headers: noHeaders, body: bytesFromString("quantum safe")))
  if code == 0 and not isOk(sent)
    code = 1502
  end
  match stdlib::http::requestFinish(take pending)
    case Ok(response)
      if code == 0 and response.status != 200
        code = 1503
      end
      if code == 0 and not (response.tls.isTls and response.tls.isPostQuantum)
        code = 1504
      end
      if code == 0 and response.tls.negotiatedGroup != "X25519MLKEM768"
        code = 1505
      end
      if code == 0 and response.body != bytesFromString("quantum safe")
        code = 1506
      end
    case Err(_)
      if code == 0
        code = 1507
      end
  end
  if not isOk(stdlib::http::serverClose(take server))
    return 1508
  end
  if code == 0 and stdlib::http::openCount() != before
    code = 1509
  end
  return code
end

"#;

/// Flagship SAL source, chunk 6.
pub const PART_6: &str = r#"function flagScratch() returns String effects [alloc, io]
do
  let base = match stdlib::os::cwd()
    case Ok(dir)
      dir
    case Err(_)
      "/tmp"
  end
  let dir = stringConcat(base, "/flagship_work")
  let _ = stdlib::fs::removeDirAll(dir)
  let _ = stdlib::fs::mkdirAll(dir)
  return dir
end

function flagshipMain() returns Int effects [alloc, io, log, net]
do
  let pure = flagBytes() + flagUtf8() + flagEncoding() + flagHash() + flagText() + flagJson()
  if pure != 0
    return pure
  end
  let host = flagTime() + flagLog() + flagOs() + flagProc()
  if host != 0
    return host
  end
  let dir = flagScratch()
  var code = flagFs(dir)
  if code == 0
    code = flagIpc(dir)
  end
  if code == 0
    code = flagSqlite(dir)
  end
  if code == 0
    code = flagCrypto()
  end
  if code == 0
    code = flagHttp()
  end
  if not isOk(stdlib::fs::removeDirAll(dir)) or stdlib::fs::exists(dir)
    return 1601
  end
  if code != 0
    return code
  end
  return 42
end

test "flagship app uses all 15 stdlib namespaces" effects [alloc, io, log, net]
do
  assertEq(flagshipMain(), 42)
end

"#;
