// Blind-audit regressions: cookie Max-Age + read-back, fail-closed redirects, UTF-8 size cap.
import assert from "node:assert/strict";
import { createCommandRunner } from "../cmds.mjs";
import { mockFetch, win } from "./cmds_mocks.mjs";

export const cases = [];
const test = (name, fn) => cases.push({ name, fn });

/** Cookie jar that, like a browser, silently drops `__Secure-`/`__Host-` on http and > `max` bytes. */
function jarDoc({ https = true, max = 4096 } = {}) {
  const jar = new Map(), written = [];
  return {
    written, jar,
    get cookie() { return [...jar].map(([k, v]) => `${k}=${v}`).join("; "); },
    set cookie(v) {
      written.push(v);
      const [pair] = v.split(";");
      const eq = pair.indexOf("=");
      const name = pair.slice(0, eq);
      if (v.length > max || (/^__(Secure|Host)-/.test(name) && (!https || !v.includes("; Secure")))) return;
      if (v.includes("; Max-Age=0")) jar.delete(name); else jar.set(name, pair.slice(eq + 1));
    },
  };
}

test("cookie_set Max-Age: omitted/negative = session, 0 deletes, N > 0 capped", async () => {
  const doc = jarDoc();
  const r = createCommandRunner({ win: win(), doc });
  const set = async (extra) => (await r.run({ k: "cookie_set", id: "c", name: "n", value: "v", ...extra })).ok;
  assert.equal(await set({}), true);
  assert.equal(await set({ maxAge: -1 }), true);
  assert.equal(await set({ maxAge: 60 }), true);
  assert.equal(await set({ maxAge: 10 ** 12 }), true);
  assert.equal(await set({ maxAge: 0 }), true);
  assert.deepEqual(doc.written, [
    "n=v; Path=/; SameSite=Lax; Secure",
    "n=v; Path=/; SameSite=Lax; Secure",
    "n=v; Path=/; SameSite=Lax; Max-Age=60; Secure",
    "n=v; Path=/; SameSite=Lax; Max-Age=34560000; Secure",
    "n=v; Path=/; SameSite=Lax; Max-Age=0; Secure",
  ]);
  assert.equal(doc.jar.has("n"), false, "Max-Age=0 deleted it");
  for (const bad of [1.5, "x", Number.NaN]) assert.equal(await set({ maxAge: bad }), false, String(bad));
});

test("cookie_set reports ok: false when the browser silently rejects the cookie", async () => {
  const http = createCommandRunner({ win: win("http://app.example/"), doc: jarDoc({ https: false }) });
  assert.equal((await http.run({ k: "cookie_set", id: "s", name: "__Secure-t", value: "v" })).ok, false);
  assert.equal((await http.run({ k: "cookie_set", id: "h", name: "__Host-t", value: "v" })).ok, false);
  assert.equal((await http.run({ k: "cookie_set", id: "p", name: "plain", value: "v" })).ok, true);
  const small = createCommandRunner({ win: win(), doc: jarDoc({ max: 64 }) });
  assert.equal((await small.run({ k: "cookie_set", id: "big", name: "big", value: "x".repeat(100) })).ok, false);
  assert.equal((await small.run({ k: "cookie_get", id: "g", name: "big" })).ok, false);
});

test("http_fetch never follows redirects without allowExternalFetch (fails closed)", async () => {
  const f = mockFetch({
    "https://app.example/opaque": () => ({ status: 0 }),
    "https://app.example/302": { status: 302, body: "moved" },
    "https://app.example/ok": { status: 200, body: "fine" },
  });
  const base = createCommandRunner({ win: win(), fetchImpl: async (url, init) => {
    const resp = await f(url, init);
    return url.endsWith("/opaque") ? { ...resp, type: "opaqueredirect", status: 0, url: "" } : resp;
  } });
  const opaque = await base.run({ k: "http_fetch", id: "o", method: "POST", url: "/opaque", body: "secret" });
  assert.equal(opaque.ok, false);
  assert.equal(f.calls[0].init.redirect, "manual");
  const moved = await base.run({ k: "http_fetch", id: "m", method: "GET", url: "/302" });
  assert.deepEqual([moved.ok, moved.status, moved.value], [false, 302, ""]);
  assert.equal((await base.run({ k: "http_fetch", id: "k", method: "GET", url: "/ok" })).value, "fine");
  const ext = createCommandRunner({ win: win(), fetchImpl: f, allowExternalFetch: true });
  await ext.run({ k: "http_fetch", id: "e", method: "GET", url: "/ok" });
  assert.equal(f.calls.at(-1).init.redirect, "follow");
});

test("http_fetch size cap counts UTF-8 bytes on the resp.text() fallback", async () => {
  const f = mockFetch({ "https://app.example/u": { status: 200, body: "éééé" } }); // 4 chars, 8 bytes
  const tight = createCommandRunner({ win: win(), fetchImpl: f, maxResponseBytes: 6 });
  assert.equal((await tight.run({ k: "http_fetch", id: "u", method: "GET", url: "/u" })).ok, false);
  const roomy = createCommandRunner({ win: win(), fetchImpl: f, maxResponseBytes: 8 });
  assert.equal((await roomy.run({ k: "http_fetch", id: "u", method: "GET", url: "/u" })).value, "éééé");
});
