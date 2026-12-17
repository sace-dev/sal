// cookie / navigate / title / prefetch / clipboard command cases.
import assert from "node:assert/strict";
import { createCommandRunner } from "../cmds.mjs";
import { win } from "./cmds_mocks.mjs";

export const cases = [];
const test = (name, fn) => cases.push({ name, fn });

test("cookie get/set: SameSite=Lax, Secure on https, injection rejected", async () => {
  const written = [], jar = new Map([["a", "1"], ["sal_t", "hello%20world"], ["z", "%E0%A4%A"]]);
  const doc = {
    get cookie() { return [...jar].map(([k, v]) => `${k}=${v}`).join("; "); },
    set cookie(v) { written.push(v); const [pair] = v.split(";"); const eq = pair.indexOf("="); jar.set(pair.slice(0, eq), pair.slice(eq + 1)); },
  };
  const r = createCommandRunner({ win: win(), doc });
  assert.equal((await r.run({ k: "cookie_get", id: "g", name: "sal_t" })).value, "hello world");
  assert.equal((await r.run({ k: "cookie_get", id: "g2", name: "nope" })).ok, false);
  assert.equal((await r.run({ k: "cookie_get", id: "g3", name: "z" })).value, "%E0%A4%A", "bad escape falls back raw");
  assert.equal((await r.run({ k: "cookie_set", id: "s", name: "sess", value: "a;b=c\r\n", maxAge: 60 })).ok, true);
  assert.equal(written[0], "sess=a%3Bb%3Dc%0D%0A; Path=/; SameSite=Lax; Max-Age=60; Secure");
  for (const name of ["a;b", "a=b", "a\r\nSet-Cookie: x", "a b", "", "a\u0001"]) {
    assert.equal((await r.run({ k: "cookie_set", id: "x", name, value: "v" })).ok, false, JSON.stringify(name));
  }
  assert.equal((await r.run({ k: "cookie_set", id: "m", name: "n", value: "v", maxAge: 1.5 })).ok, false);
  assert.equal(written.length, 1);
  const http = createCommandRunner({ win: win("http://localhost:8080/"), doc });
  await http.run({ k: "cookie_set", id: "s", name: "n", value: "v" });
  assert.equal(written[1], "n=v; Path=/; SameSite=Lax");
});

test("navigate/title/prefetch/clipboard delegate", async () => {
  const nav = [], pre = [], clip = [];
  const doc = { title: "" };
  const r = createCommandRunner({
    win: win(), doc, router: { navigate: (p, o) => nav.push([p, o.replace]) },
    chunkLoader: { prefetchChunk: async (c) => pre.push(c) },
    clipboard: { writeText: async (t) => clip.push(t) },
  });
  assert.equal(await r.run({ k: "navigate", path: "/docs?q=1", replace: true }), null);
  await r.run({ k: "navigate", path: "//evil.example" });
  await r.run({ k: "navigate", path: "javascript:alert(1)" });
  assert.deepEqual(nav, [["/docs?q=1", true]]);
  await r.run({ k: "title", text: "Hi" });
  assert.equal(doc.title, "Hi");
  await r.run({ k: "prefetch_chunk", chunk: "/play.wasm" });
  assert.deepEqual(pre, ["/play.wasm"]);
  assert.deepEqual(await r.run({ k: "clipboard_copy", id: "c", text: "copy me" }), { kind: "clipboard", id: "c", value: "", checked: false, ok: true, status: 0 });
  assert.deepEqual(clip, ["copy me"]);
  assert.equal((await createCommandRunner({ win: win() }).run({ k: "clipboard_copy", id: "c", text: "x" })).ok, false);
  assert.equal(await r.run({ k: "unknown" }), null);
});
