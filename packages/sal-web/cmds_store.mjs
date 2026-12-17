// `localStorage` (kv_*) and `document.cookie` (cookie_*) capabilities for `cmds.mjs`.
// Both fail closed with `ok: false` (quota, private-mode `SecurityError`, invalid names).

import { reply, str, validKey } from "./cmds_util.mjs";

// RFC 6265 cookie-name = RFC 7230 token: no CTLs, separators, `;`, `=`, whitespace.
const COOKIE_NAME_RE = /^[!#$%&'*+\-.^_`|~0-9A-Za-z]{1,128}$/;
const MAX_COOKIE_VALUE = 4096;
const MAX_COOKIE_AGE = 400 * 24 * 3600;

/** `localStorage` capability namespaced by `prefix`; a missing key replies `ok: false`. */
export function createKv(getStorage, prefix) {
  return function runKv(cmd) {
    const id = cmd.id;
    if (!validKey(cmd.key)) return reply("kv", id, "", false);
    const full = prefix + cmd.key;
    try {
      const st = getStorage();
      if (!st) return reply("kv", id, "", false);
      if (cmd.k === "kv_get") {
        const v = st.getItem(full);
        return v === null || v === undefined ? reply("kv", id, "", false) : reply("kv", id, v, true);
      }
      if (cmd.k === "kv_set") {
        st.setItem(full, str(cmd.value));
        return reply("kv", id, "", true);
      }
      st.removeItem(full);
      return reply("kv", id, "", true);
    } catch {
      return reply("kv", id, "", false); // QuotaExceededError / SecurityError (private mode)
    }
  };
}

function rawCookie(doc, name) {
  for (const part of String(doc.cookie ?? "").split(";")) {
    const eq = part.indexOf("=");
    if (eq >= 0 && part.slice(0, eq).trim() === name) return part.slice(eq + 1).trim();
  }
  return null;
}

function readCookie(doc, id, name) {
  const rawVal = rawCookie(doc, name);
  if (rawVal === null) return reply("cookie", id, "", false);
  try { return reply("cookie", id, decodeURIComponent(rawVal), true); } catch { return reply("cookie", id, rawVal, true); }
}

/** `Max-Age` attribute: omitted (session) when absent or negative, `0` deletes, else capped. */
function maxAgeAttr(maxAge) {
  if (maxAge === undefined || maxAge === null) return "";
  const age = Number(maxAge);
  if (!Number.isFinite(age)) return null;
  if (age < 0) return "";
  if (!Number.isInteger(age)) return null;
  return `; Max-Age=${Math.min(age, MAX_COOKIE_AGE)}`;
}

/**
 * `document.cookie` capability: RFC token names, URL-encoded values, `Path=/; SameSite=Lax`
 * (+ `Secure` on https). A non-delete write is read back, so a cookie the browser silently
 * rejected (too large, `__Secure-` / `__Host-` on `http:`) replies `ok: false`.
 */
export function createCookies(getDoc, isHttps) {
  return function runCookie(cmd) {
    const { id, name } = cmd;
    if (typeof name !== "string" || !COOKIE_NAME_RE.test(name)) return reply("cookie", id, "", false);
    try {
      const doc = getDoc();
      if (!doc) return reply("cookie", id, "", false);
      if (cmd.k === "cookie_get") return readCookie(doc, id, name);
      const value = str(cmd.value);
      const age = maxAgeAttr(cmd.maxAge);
      if (value.length > MAX_COOKIE_VALUE || age === null) return reply("cookie", id, "", false);
      const encoded = encodeURIComponent(value);
      let cookie = `${name}=${encoded}; Path=/; SameSite=Lax${age}`;
      if (isHttps()) cookie += "; Secure";
      doc.cookie = cookie;
      if (age === "; Max-Age=0") return reply("cookie", id, "", true);
      return reply("cookie", id, "", rawCookie(doc, name) === encoded);
    } catch {
      return reply("cookie", id, "", false);
    }
  };
}
