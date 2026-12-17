// Global keyboard shortcuts for `cmds.mjs`: `shortcut_add` / `shortcut_del`. One lazily attached
// `keydown` listener on `win` dispatches `{ kind: "key", id, value: combo }` for each matching combo.

import { CONTROL_RE, reply, safeGet, validKey } from "./cmds_util.mjs";

const MODS = ["alt", "ctrl", "meta", "mod", "shift"];
const KEY_ALIAS = Object.freeze({ esc: "escape", " ": "space", spacebar: "space" });
export const MAX_SHORTCUTS = 64;
const MAX_COMBO_LEN = 64;
const KINDS = new Set(["shortcut_add", "shortcut_del"]);
const EDITABLE_TAGS = new Set(["INPUT", "TEXTAREA", "SELECT"]);

const normKey = (k) => KEY_ALIAS[k] ?? k;

/** Normalize `"Shift+Mod+K"` -> `"mod+shift+k"` (modifiers sorted, key last); `null` when invalid. */
export function normalizeCombo(raw) {
  if (typeof raw !== "string" || raw.length === 0 || raw.length > MAX_COMBO_LEN || CONTROL_RE.test(raw)) return null;
  const lower = raw.toLowerCase();
  const plusKey = lower === "+" || lower.endsWith("++");
  const parts = (plusKey ? lower.slice(0, -1) : lower).split("+").map((p) => p.trim());
  const key = plusKey ? "+" : normKey(parts.pop() ?? "");
  if (plusKey && parts.at(-1) === "") parts.pop();
  if (key === "" || MODS.includes(key)) return null;
  const mods = new Set();
  for (const p of parts) {
    if (!MODS.includes(p) || mods.has(p)) return null;
    mods.add(p);
  }
  return { combo: [...MODS.filter((m) => mods.has(m)), key].join("+"), mods, key };
}

function isEditable(t) {
  if (!t || typeof t !== "object") return false;
  return EDITABLE_TAGS.has(String(t.tagName ?? "").toUpperCase()) || t.isContentEditable === true ||
    String(t.contentEditable ?? "").toLowerCase() === "true";
}

// A shifted symbol (`?` = Shift+/ on US layouts) already encodes Shift in `e.key`: only an explicit
// `shift+` in the combo makes Shift significant for single non-letter keys.
function matches(sc, e) {
  const key = normKey(String(e.key ?? "").toLowerCase());
  if (sc.key !== key) return false;
  const anyShift = !sc.mods.has("shift") && key.length === 1 && key.toLowerCase() === key.toUpperCase();
  if (sc.mods.has("alt") !== (e.altKey === true)) return false;
  if (!anyShift && sc.mods.has("shift") !== (e.shiftKey === true)) return false;
  if (sc.mods.has("mod")) {
    if (!(e.metaKey || e.ctrlKey)) return false;
    return (!sc.mods.has("ctrl") || e.ctrlKey === true) && (!sc.mods.has("meta") || e.metaKey === true);
  }
  return sc.mods.has("ctrl") === (e.ctrlKey === true) && sc.mods.has("meta") === (e.metaKey === true);
}

/** `opts`: `{ win, doc, emit, alive }`. */
export function createShortcuts({ win, doc, emit, alive }) {
  const shortcuts = new Map();
  let attached = null;

  function onKey(e) {
    if (!alive() || !e || e.isComposing === true) return; // keys typed into an IME belong to it
    const target = e.target ?? safeGet(() => doc?.activeElement);
    const editing = isEditable(target);
    let hit = false;
    for (const [id, sc] of shortcuts) {
      if (!matches(sc, e)) continue;
      const chord = sc.mods.has("mod") || sc.mods.has("ctrl") || sc.mods.has("meta") || sc.mods.has("alt");
      if (editing && !chord && sc.key !== "escape") continue;
      hit = true;
      emit(reply("key", id, sc.combo, true, 0));
    }
    if (hit) safeGet(() => e.preventDefault?.());
  }

  function sync() {
    if (shortcuts.size > 0 && !attached && typeof win?.addEventListener === "function") {
      attached = win;
      win.addEventListener("keydown", onKey);
    } else if (shortcuts.size === 0 && attached) {
      safeGet(() => attached.removeEventListener("keydown", onKey));
      attached = null;
    }
  }

  function run(cmd) {
    if (!validKey(cmd.id)) return null;
    if (cmd.k === "shortcut_del") shortcuts.delete(cmd.id);
    else {
      const sc = normalizeCombo(cmd.value);
      if (sc && (shortcuts.has(cmd.id) || shortcuts.size < MAX_SHORTCUTS)) shortcuts.set(cmd.id, sc);
    }
    sync();
    return null;
  }

  function dispose() {
    shortcuts.clear();
    sync();
  }

  return { kinds: KINDS, run, dispose, get size() { return shortcuts.size; } };
}
