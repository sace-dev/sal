// `fetch` (http_fetch) capability for `cmds.mjs`: origin allowlist (same-origin by default),
// method allowlist, timeout, response-size cap and off-origin redirect rejection.

import { CONTROL_RE, MAX_URL_LEN, reply, safeGet } from "./cmds_util.mjs";

const METHODS = new Set(["GET", "POST", "PUT", "DELETE"]);

/** Resolve a fetch URL against the page; returns a `URL` or `null` when disallowed. */
export function resolveFetchUrl(raw, { baseHref, allowExternalFetch = false, allowedOrigins = [] } = {}) {
  if (typeof raw !== "string" || raw.length === 0 || raw.length > MAX_URL_LEN) return null;
  if (CONTROL_RE.test(raw) || raw.includes("\\")) return null;
  let base, url;
  try {
    base = new URL(baseHref || "http://localhost/");
    url = new URL(raw, base);
  } catch {
    return null;
  }
  if (url.protocol !== "http:" && url.protocol !== "https:") return null;
  if (url.username || url.password) return null;
  if (url.origin === base.origin) return url;
  if (allowExternalFetch || allowedOrigins.includes(url.origin)) return url;
  return null;
}

async function readCapped(resp, maxBytes) {
  const len = Number(safeGet(() => resp.headers?.get?.("content-length")));
  if (Number.isFinite(len) && len > maxBytes) return null;
  const reader = safeGet(() => resp.body?.getReader?.());
  if (!reader) {
    const text = await resp.text();
    return new TextEncoder().encode(text).byteLength > maxBytes ? null : text; // UTF-8 bytes, not UTF-16 units
  }
  const parts = [];
  let total = 0;
  for (;;) {
    const { done, value } = await reader.read();
    if (done) break;
    total += value.byteLength;
    if (total > maxBytes) { safeGet(() => reader.cancel()); return null; }
    parts.push(value);
  }
  const all = new Uint8Array(total);
  let at = 0;
  for (const p of parts) { all.set(p, at); at += p.byteLength; }
  return new TextDecoder().decode(all);
}

function contentTypeFor(body) {
  try { JSON.parse(body); return "application/json"; } catch { return "text/plain;charset=UTF-8"; }
}

/** `policy`: `{ baseHref, allowExternalFetch, allowedOrigins, maxResponseBytes, timeoutMs }`. */
export function createHttp(getFetch, policy, inflight) {
  return async function runHttp(cmd) {
    const id = cmd.id;
    const method = typeof cmd.method === "string" ? cmd.method.toUpperCase() : "GET";
    const url = resolveFetchUrl(cmd.url, policy);
    const fetchImpl = getFetch();
    if (!url || !METHODS.has(method) || typeof fetchImpl !== "function") return reply("http", id, "", false);
    const sameOrigin = url.origin === new URL(policy.baseHref || "http://localhost/").origin;
    const body = method === "GET" || typeof cmd.body !== "string" || cmd.body === "" ? undefined : cmd.body;
    const ctl = typeof AbortController === "function" ? new AbortController() : null;
    const timer = ctl ? setTimeout(() => ctl.abort(), policy.timeoutMs) : 0;
    if (ctl) inflight.add(ctl);
    try {
      // Without `allowExternalFetch` redirects are never followed: a same-origin endpoint must not
      // bounce the request (and its body) to another origin before `resp.url` could be checked.
      const redirect = policy.allowExternalFetch ? "follow" : "manual";
      const init = { method, credentials: sameOrigin ? "same-origin" : "omit", redirect, signal: ctl?.signal };
      if (body !== undefined) { init.body = body; init.headers = { "content-type": contentTypeFor(body) }; }
      const resp = await fetchImpl(url.href, init);
      if (redirect === "manual" && (resp.type === "opaqueredirect" || (resp.status >= 300 && resp.status < 400))) {
        return reply("http", id, "", false, resp.status);
      }
      if (resp.url && !resolveFetchUrl(resp.url, policy)) return reply("http", id, "", false, 0);
      const text = await readCapped(resp, policy.maxResponseBytes);
      if (text === null) return reply("http", id, "", false, resp.status);
      return reply("http", id, text, resp.ok, resp.status);
    } catch {
      return reply("http", id, "", false, 0);
    } finally {
      if (ctl) { clearTimeout(timer); inflight.delete(ctl); }
    }
  };
}
