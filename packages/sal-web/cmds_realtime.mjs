// WebSocket (`ws_*`) + Server-Sent Events (`sse_*`) commands for `cmds.mjs`: same-origin by default,
// no `ws:` / `http:` from `https:` pages, no credentials in URLs, 1 MiB UTF-8 message cap, max 8 open.

import { CONTROL_RE, MAX_URL_LEN, reply, safeGet, str, validKey } from "./cmds_util.mjs";

export const MAX_CONNECTIONS = 8;
export const MAX_MESSAGE_BYTES = 1024 * 1024;
const KINDS = new Set(["ws_connect", "ws_send", "ws_close", "sse_connect", "sse_close"]);
const UPGRADE = Object.freeze({ "http:": "ws:", "https:": "wss:" });
const DOWNGRADE = Object.freeze({ "ws:": "http:", "wss:": "https:" });

/** UTF-8 byte length without encoding short strings. */
export function utf8Bytes(s) {
  if (s.length * 3 <= MAX_MESSAGE_BYTES) return s.length;
  return s.length > MAX_MESSAGE_BYTES ? s.length : new TextEncoder().encode(s).byteLength;
}

/** Resolve a `ws` (`ws:`/`wss:`, relative paths upgraded) or `sse` (`http:`/`https:`) URL; `null` if blocked. */
export function resolveRealtimeUrl(raw, kind, { baseHref, allowExternalFetch = false, allowedOrigins = [] } = {}) {
  if (typeof raw !== "string" || raw.length === 0 || raw.length > MAX_URL_LEN) return null;
  if (CONTROL_RE.test(raw) || raw.includes("\\")) return null;
  let base, url;
  try {
    base = new URL(baseHref || "http://localhost/");
    url = new URL(raw, base);
    if (kind === "ws" && UPGRADE[url.protocol]) url.protocol = UPGRADE[url.protocol];
  } catch {
    return null;
  }
  const ok = kind === "ws" ? ["ws:", "wss:"] : ["http:", "https:"];
  if (!ok.includes(url.protocol) || url.username || url.password) return null;
  if (base.protocol === "https:" && (url.protocol === "ws:" || url.protocol === "http:")) return null;
  const httpUrl = new URL(url.href);
  if (DOWNGRADE[url.protocol]) httpUrl.protocol = DOWNGRADE[url.protocol];
  if (httpUrl.origin === base.origin) return url;
  if (allowExternalFetch || allowedOrigins.includes(url.origin) || allowedOrigins.includes(httpUrl.origin)) return url;
  return null;
}

/** `opts`: `{ win, policy, emit, alive, WebSocketImpl, EventSourceImpl }`. */
export function createRealtime(opts) {
  const { win, policy, emit, alive } = opts;
  const conns = new Map();
  const fail = (kind, id, why, status = 0) => reply(kind, id, why, false, status);

  function drop(id) {
    const c = conns.get(id);
    if (!c) return;
    conns.delete(id);
    safeGet(() => c.obj.close());
  }

  function connect(kind, cmd) {
    const id = cmd.id;
    if (!validKey(id)) return fail(kind, id, "invalid id");
    const url = resolveRealtimeUrl(cmd.url, kind, policy);
    if (!url) return fail(kind, id, "blocked url"); // a blocked reconnect keeps the live socket
    drop(id);
    if (conns.size >= MAX_CONNECTIONS) return fail(kind, id, "too many connections");
    const Impl = kind === "ws"
      ? opts.WebSocketImpl ?? safeGet(() => win?.WebSocket) ?? globalThis.WebSocket
      : opts.EventSourceImpl ?? safeGet(() => win?.EventSource) ?? globalThis.EventSource;
    if (typeof Impl !== "function") return fail(kind, id, "unsupported");
    let obj;
    try {
      obj = kind === "ws" ? new Impl(url.href) : new Impl(url.href, { withCredentials: false });
    } catch {
      return fail(kind, id, "connect failed");
    }
    const entry = { kind, obj };
    conns.set(id, entry);
    const live = () => conns.get(id) === entry && alive();
    const on = (type, fn) => safeGet(() => obj.addEventListener(type, (e) => { if (live()) fn(e ?? {}); }));
    on("open", () => emit(reply(kind, id, "", true, 1)));
    on("message", (e) => {
      if (typeof e.data !== "string") return; // text frames only
      if (utf8Bytes(e.data) > MAX_MESSAGE_BYTES) { drop(id); emit(fail(kind, id, "message too large", 413)); return; }
      emit(reply(kind, id, e.data, true, 2));
    });
    on("error", () => {
      if (kind === "sse" && obj.readyState === 2) conns.delete(id); // EventSource gave up
      emit(fail(kind, id, "error"));
    });
    if (kind === "ws") {
      on("close", (e) => { conns.delete(id); emit(reply("ws", id, String(e.reason ?? ""), e.wasClean !== false, 3)); });
    }
    return null;
  }

  function send(cmd) {
    const c = conns.get(cmd.id);
    if (!c || c.kind !== "ws" || c.obj.readyState !== 1) return fail("ws", cmd.id, "not open");
    const value = str(cmd.value);
    if (utf8Bytes(value) > MAX_MESSAGE_BYTES) return fail("ws", cmd.id, "message too large");
    try { c.obj.send(value); } catch { return fail("ws", cmd.id, "send failed"); }
    return null;
  }

  function run(cmd) {
    switch (cmd.k) {
      case "ws_connect": return connect("ws", cmd);
      case "sse_connect": return connect("sse", cmd);
      case "ws_send": return send(cmd);
      case "ws_close": case "sse_close":
        if (conns.get(cmd.id)?.kind === cmd.k.slice(0, -6)) drop(cmd.id);
        return null;
      default: return null;
    }
  }

  const dispose = () => { for (const id of [...conns.keys()]) drop(id); };

  return { kinds: KINDS, run, dispose, get size() { return conns.size; } };
}
