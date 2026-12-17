// sal-ui/v1 browser capability command runner: executes `AppCmd`s emitted in a `SalFrame` and turns
// async results into `SalEvent` replies. Zero dependencies, strict ES2022. Every capability fails
// closed with `ok: false` instead of throwing (private browsing, quota, missing IndexedDB, CSP, ...).

import { createHttp } from "./cmds_http.mjs";
import { createIdb } from "./cmds_idb.mjs";
import { createRealtime } from "./cmds_realtime.mjs";
import { createShortcuts } from "./cmds_shortcuts.mjs";
import { createCookies, createKv } from "./cmds_store.mjs";
import { createUx } from "./cmds_ux.mjs";
import { isInternalPath, reply, safeGet, str } from "./cmds_util.mjs";

export { isInternalPath, reply } from "./cmds_util.mjs";

export const MAX_CMDS_PER_FRAME = 64;
const REPLY_KIND = Object.freeze({
  kv_get: "kv", kv_set: "kv", kv_del: "kv", db_get: "db", db_put: "db", db_del: "db", db_list: "db",
  http_fetch: "http", cookie_get: "cookie", cookie_set: "cookie", clipboard_copy: "clipboard",
  ws_connect: "ws", ws_send: "ws", sse_connect: "sse", set_timeout: "timer",
});

/** The `SalEvent.kind` a command replies with, or `null` for fire-and-forget / unknown commands. */
export function replyKindOf(cmd) {
  return cmd && typeof cmd.k === "string" && Object.hasOwn(REPLY_KIND, cmd.k) ? REPLY_KIND[cmd.k] : null;
}

/**
 * Run a frame's commands in microtasks. Nothing runs or replies once `isLive()` is false (app
 * destroyed). Commands past `MAX_CMDS_PER_FRAME` that expect a reply get `ok: false, status: 429`.
 */
export function runFrameCmds(cmds, { runner, dispatch, isLive, onError }) {
  cmds.forEach((cmd, i) => {
    const overflow = i >= MAX_CMDS_PER_FRAME;
    const kind = overflow ? replyKindOf(cmd) : null;
    if (overflow && (kind === null || cmd.id === undefined || cmd.id === null || cmd.id === "")) return;
    Promise.resolve()
      .then(() => (!isLive() ? null : overflow ? reply(kind, cmd.id, "", false, 429) : runner.run(cmd)))
      .then((ev) => { if (ev && isLive()) dispatch(ev); }, onError);
  });
}
export { resolveFetchUrl } from "./cmds_http.mjs";

async function runPrefetch(chunkLoader, chunk) {
  const pf = chunkLoader?.prefetchChunk ?? chunkLoader?.prefetch;
  if (typeof pf !== "function" || typeof chunk !== "string") return;
  try { await pf.call(chunkLoader, chunk); } catch { /* best-effort warmup */ }
}

async function runClipboard(cb, cmd) {
  if (!cb || typeof cb.writeText !== "function") return reply("clipboard", cmd.id, "", false);
  try { await cb.writeText(str(cmd.text)); return reply("clipboard", cmd.id, "", true); } catch { return reply("clipboard", cmd.id, "", false); }
}

/**
 * Create the `AppCmd` runner. `run(cmd)` resolves to a `SalEvent` reply, or `null` for fire-and-forget
 * and unknown commands. Timers, shortcuts and WS/SSE push later events through `dispatch` (only while
 * `isLive()`). Seams: `setTimeoutImpl`, `clearTimeoutImpl`, `WebSocketImpl`, `EventSourceImpl`.
 * `dispose()` aborts in-flight `http_fetch`, clears timers, the `keydown` listener and every socket.
 */
export function createCommandRunner(options = {}) {
  const {
    win = globalThis.window, doc = globalThis.document, storage, idb, fetchImpl, router, chunkLoader,
    allowExternalFetch = false, allowedOrigins = [], kvPrefix = "sal:", dbName = "sal_app_db",
    maxResponseBytes = 4 * 1024 * 1024, timeoutMs = 15000, clipboard, dispatch, isLive = () => true,
  } = options;
  const location = () => safeGet(() => win?.location);
  const policy = {
    allowExternalFetch, allowedOrigins: [...allowedOrigins], maxResponseBytes, timeoutMs,
    get baseHref() { return safeGet(() => location()?.href) ?? "http://localhost/"; },
  };
  const inflight = new Set();
  let disposed = false;
  const emit = (ev) => { if (!disposed && isLive() && typeof dispatch === "function") dispatch(ev); };
  const hostOpts = { ...options, win, doc, policy, emit, alive: () => !disposed && isLive() };
  const host = [createUx(hostOpts), createShortcuts(hostOpts), createRealtime(hostOpts)];
  const runKv = createKv(() => storage ?? safeGet(() => win?.localStorage), kvPrefix);
  const runDb = createIdb(() => idb ?? safeGet(() => win?.indexedDB), dbName);
  const getFetch = () => fetchImpl ?? safeGet(() => win?.fetch?.bind(win)) ?? globalThis.fetch;
  const runHttp = createHttp(getFetch, policy, inflight);
  const runCookie = createCookies(() => doc, () => location()?.protocol === "https:");

  async function run(cmd) {
    if (!cmd || typeof cmd !== "object" || typeof cmd.k !== "string" || disposed) return null;
    switch (cmd.k) {
      case "navigate":
        if (isInternalPath(cmd.path)) router?.navigate?.(cmd.path, { replace: cmd.replace === true });
        return null;
      case "title":
        if (doc) doc.title = str(cmd.text).slice(0, 512);
        return null;
      case "prefetch_chunk":
        await runPrefetch(chunkLoader, cmd.chunk);
        return null;
      case "kv_get": case "kv_set": case "kv_del": return runKv(cmd);
      case "db_get": case "db_put": case "db_del": case "db_list": return runDb(cmd);
      case "http_fetch": return runHttp(cmd);
      case "cookie_get": case "cookie_set": return runCookie(cmd);
      case "clipboard_copy": return runClipboard(clipboard ?? safeGet(() => win?.navigator?.clipboard), cmd);
      default: return host.find((h) => h.kinds.has(cmd.k))?.run(cmd) ?? null;
    }
  }

  function dispose() {
    disposed = true;
    for (const ctl of inflight) safeGet(() => ctl.abort());
    inflight.clear();
    for (const h of host) safeGet(() => h.dispose());
  }

  return { run, dispose };
}
