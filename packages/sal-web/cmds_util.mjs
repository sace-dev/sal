// Shared helpers for the sal-ui/v1 command runner (`cmds.mjs`). Zero dependencies, ES2022.

export const CONTROL_RE = /[\u0000-\u001f\u007f]/;
export const MAX_URL_LEN = 4096;
const MAX_KEY_LEN = 512;

/** Build an exact `sal-ui/v1` `SalEvent` reply. */
export function reply(kind, id, value = "", ok = true, status = 0) {
  return { kind, id: String(id ?? ""), value: value == null ? "" : String(value), checked: false, ok: Boolean(ok), status };
}

export function str(v) {
  return typeof v === "string" ? v : "";
}

export function validKey(key) {
  return typeof key === "string" && key.length > 0 && key.length <= MAX_KEY_LEN;
}

/** Run `fn`, mapping any throw (e.g. `SecurityError` on a getter) to `undefined`. */
export function safeGet(fn) {
  try { return fn(); } catch { return undefined; }
}

/** Internal SPA path check for `navigate`: `/...` but never protocol-relative `//host`. */
export function isInternalPath(path) {
  return typeof path === "string" && path.length <= MAX_URL_LEN && path.startsWith("/") &&
    !path.startsWith("//") && !CONTROL_RE.test(path) && !path.includes("\\");
}
