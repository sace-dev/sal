// shortcut_add / shortcut_del command cases (global `keydown` listener).
import assert from "node:assert/strict";
import { createCommandRunner } from "../cmds.mjs";
import { normalizeCombo } from "../cmds_shortcuts.mjs";
import { el, fakeDoc, fakeWin } from "./cmds_ux_mocks.mjs";

export const cases = [];
const test = (name, fn) => cases.push({ name, fn });

const key = (k, mods = {}, target = null) => {
  const e = { key: k, target, prevented: 0, ...mods };
  e.preventDefault = () => { e.prevented += 1; };
  return e;
};

test("normalizeCombo sorts modifiers and rejects junk", () => {
  assert.equal(normalizeCombo("Shift+Mod+K").combo, "mod+shift+k");
  assert.equal(normalizeCombo("ESC").combo, "escape");
  assert.equal(normalizeCombo("mod+/").combo, "mod+/");
  assert.equal(normalizeCombo("shift+?").combo, "shift+?");
  assert.equal(normalizeCombo("ctrl++").combo, "ctrl++");
  for (const bad of ["", "mod+", "hyper+k", "mod+mod+k", "shift", "a\u0000", "x".repeat(65), 7]) {
    assert.equal(normalizeCombo(bad), null, JSON.stringify(bad));
  }
});

test("shortcut_add: lazy listener, mod+k on meta or ctrl, escape, preventDefault", async () => {
  const win = fakeWin(), events = [];
  const r = createCommandRunner({ win, doc: fakeDoc(), dispatch: (ev) => events.push(ev) });
  assert.equal(win.count("keydown"), 0, "no listener before the first shortcut");
  await r.run({ k: "shortcut_add", id: "palette", value: "Mod+K" });
  await r.run({ k: "shortcut_add", id: "close", value: "escape" });
  await r.run({ k: "shortcut_add", id: "help", value: "shift+?" });
  assert.equal(win.count("keydown"), 1, "a single listener");
  const e1 = key("k", { metaKey: true });
  win.fire("keydown", e1);
  win.fire("keydown", key("K", { ctrlKey: true }));
  win.fire("keydown", key("k"));
  win.fire("keydown", key("k", { metaKey: true, altKey: true }));
  const esc = key("Escape");
  win.fire("keydown", esc);
  win.fire("keydown", key("?", { shiftKey: true }));
  assert.equal(e1.prevented, 1);
  assert.equal(esc.prevented, 1);
  assert.deepEqual(events.map((e) => [e.kind, e.id, e.value, e.ok, e.status]), [
    ["key", "palette", "mod+k", true, 0], ["key", "palette", "mod+k", true, 0],
    ["key", "close", "escape", true, 0], ["key", "help", "shift+?", true, 0],
  ]);
});

test("plain-key shortcuts are ignored while typing; chords and escape still fire", async () => {
  const win = fakeWin(), events = [];
  const r = createCommandRunner({ win, doc: fakeDoc(), dispatch: (ev) => events.push(ev) });
  await r.run({ k: "shortcut_add", id: "slash", value: "/" });
  await r.run({ k: "shortcut_add", id: "save", value: "mod+s" });
  await r.run({ k: "shortcut_add", id: "esc", value: "escape" });
  const input = el("input"), area = el("textarea"), editor = { tagName: "DIV", isContentEditable: true };
  for (const t of [input, area, el("select"), editor]) {
    const plain = key("/", {}, t);
    win.fire("keydown", plain);
    assert.equal(plain.prevented, 0, "typing a '/' is never swallowed");
  }
  win.fire("keydown", key("s", { ctrlKey: true }, input));
  win.fire("keydown", key("Escape", {}, area));
  win.fire("keydown", key("/", {}, el("div")));
  assert.deepEqual(events.map((e) => e.id), ["save", "esc", "slash"]);
});

test("shortcut_del removes; dispose detaches the listener; max 64", async () => {
  const win = fakeWin(), events = [];
  const r = createCommandRunner({ win, doc: fakeDoc(), dispatch: (ev) => events.push(ev) });
  await r.run({ k: "shortcut_add", id: "a", value: "mod+k" });
  await r.run({ k: "shortcut_del", id: "a" });
  win.fire("keydown", key("k", { metaKey: true }));
  assert.equal(events.length, 0);
  assert.equal(win.count("keydown"), 0, "last shortcut removed -> listener removed");
  for (let i = 0; i < 70; i += 1) await r.run({ k: "shortcut_add", id: `s${i}`, value: `alt+${i}` });
  win.fire("keydown", key("63", { altKey: true }));
  win.fire("keydown", key("64", { altKey: true }));
  assert.deepEqual(events.map((e) => e.id), ["s63"], "shortcuts past 64 are not registered");
  r.dispose();
  assert.equal(win.count("keydown"), 0, "dispose removes the keydown listener");
  win.fire("keydown", key("1", { altKey: true }));
  assert.equal(events.length, 1);
});
