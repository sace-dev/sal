// Browser UX commands for `cmds.mjs`: `set_theme`, `set_timeout` / `cancel_timer`, `focus`,
// `scroll_to`, `set_meta`. Element lookups never interpolate app strings into CSS selectors.

import { reply, safeGet, str, validKey } from "./cmds_util.mjs";

const THEMES = new Set(["dark", "light", "system"]);
const META_NAMES = new Set(["description", "theme-color", "og:title", "og:description", "og:image", "robots"]);
const CONTROL_ALL = /[\u0000-\u001f\u007f]/g;
export const MAX_TIMERS = 64;
export const MAX_TIMER_MS = 3_600_000;
const MAX_META_LEN = 512;
const KINDS = new Set(["set_theme", "set_timeout", "cancel_timer", "focus", "scroll_to", "set_meta"]);

/** First element under `scope` (a constant selector, then exact attribute compare) matching `test`. */
export function findElement(scope, selector, test) {
  const list = safeGet(() => scope?.querySelectorAll?.(selector));
  if (!list) return null;
  for (const el of list) if (safeGet(() => test(el))) return el;
  return null;
}

function applyTheme({ win, doc, root }, value) {
  if (!THEMES.has(value)) return;
  const sysLight = () => safeGet(() => win?.matchMedia?.("(prefers-color-scheme: light)")?.matches) === true;
  const theme = value === "system" ? (sysLight() ? "light" : "dark") : value;
  for (const el of [safeGet(() => doc?.documentElement), root]) safeGet(() => el?.setAttribute?.("data-sal-theme", theme));
}

function scrollTo({ win, doc, root }, target, value) {
  const behavior = value === "smooth" ? "smooth" : "auto";
  if (target === "top") { safeGet(() => win?.scrollTo?.({ top: 0, left: 0, behavior })); return; }
  const want = target.startsWith("#") ? target.slice(1) : target.startsWith("id:") ? target.slice(3) : "";
  if (want === "") return;
  const el = findElement(root ?? doc, "[id],[data-sal-id]", (e) => e.getAttribute("id") === want || e.getAttribute("data-sal-id") === want);
  safeGet(() => el?.scrollIntoView?.({ behavior }));
}

function setMeta(doc, key, value) {
  if (!META_NAMES.has(key)) return;
  const head = safeGet(() => doc?.head);
  if (!head) return;
  const content = value.replace(CONTROL_ALL, "").slice(0, MAX_META_LEN);
  const attr = key.startsWith("og:") ? "property" : "name";
  let el = findElement(head, "meta", (e) => e.getAttribute(attr) === key);
  if (!el) {
    el = safeGet(() => doc.createElement("meta"));
    if (!el) return;
    el.setAttribute(attr, key);
    safeGet(() => head.appendChild(el));
  }
  safeGet(() => el.setAttribute("content", content));
}

/** `opts`: `{ win, doc, root, emit, alive, setTimeoutImpl, clearTimeoutImpl }`. */
export function createUx(opts) {
  const { win, doc, root, emit, alive } = opts;
  const setT = opts.setTimeoutImpl ?? safeGet(() => win?.setTimeout?.bind(win)) ?? globalThis.setTimeout;
  const clearT = opts.clearTimeoutImpl ?? safeGet(() => win?.clearTimeout?.bind(win)) ?? globalThis.clearTimeout;
  const timers = new Map();
  const env = { win, doc, root };

  function cancel(id) {
    if (!timers.has(id)) return;
    safeGet(() => clearT(timers.get(id)));
    timers.delete(id);
  }

  function setTimer(cmd) {
    const id = cmd.id;
    if (!validKey(id)) return null;
    cancel(id);
    if (timers.size >= MAX_TIMERS) return reply("timer", id, "", false, 429);
    const raw = Number(cmd.ms);
    const ms = raw === Infinity ? MAX_TIMER_MS : Number.isFinite(raw) ? Math.min(Math.max(Math.floor(raw), 0), MAX_TIMER_MS) : 0;
    const handle = setT(() => {
      if (timers.get(id) !== handle) return;
      timers.delete(id);
      if (alive()) emit(reply("timer", id, "", true, 0));
    }, ms);
    timers.set(id, handle);
    return null;
  }

  function run(cmd) {
    switch (cmd.k) {
      case "set_theme": applyTheme(env, cmd.value); return null;
      case "set_timeout": return setTimer(cmd);
      case "cancel_timer": if (typeof cmd.id === "string") cancel(cmd.id); return null;
      case "focus": {
        if (!validKey(cmd.id)) return null;
        const el = findElement(root ?? doc, "[data-sal-id]", (e) => e.getAttribute("data-sal-id") === cmd.id);
        safeGet(() => el?.focus?.());
        return null;
      }
      case "scroll_to": if (typeof cmd.target === "string") scrollTo(env, cmd.target, cmd.value); return null;
      case "set_meta": if (typeof cmd.key === "string") setMeta(doc, cmd.key, str(cmd.value)); return null;
      default: return null;
    }
  }

  function dispose() {
    for (const id of [...timers.keys()]) cancel(id);
  }

  return { kinds: KINDS, run, dispose, get timerCount() { return timers.size; } };
}
