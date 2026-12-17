// kv / db / http command cases.
import assert from "node:assert/strict";
import { createCommandRunner, resolveFetchUrl } from "../cmds.mjs";
import { mockFetch, mockIndexedDb, mockStorage, win } from "./cmds_mocks.mjs";

export const cases = [];
const test = (name, fn) => cases.push({ name, fn });

test("kv get/set/del namespaced + quota/private-mode fail closed", async () => {
  const storage = mockStorage({ quota: 1 });
  const r = createCommandRunner({ win: win(), storage });
  assert.deepEqual(await r.run({ k: "kv_set", id: "a", key: "theme", value: "dark" }), { kind: "kv", id: "a", value: "", checked: false, ok: true, status: 0 });
  assert.equal(storage.map.get("sal:theme"), "dark");
  assert.equal((await r.run({ k: "kv_get", id: "b", key: "theme" })).value, "dark");
  assert.equal((await r.run({ k: "kv_set", id: "q", key: "x", value: "1" })).ok, false, "quota error -> ok:false");
  assert.equal((await r.run({ k: "kv_del", id: "c", key: "theme" })).ok, true);
  assert.equal((await r.run({ k: "kv_get", id: "d", key: "theme" })).ok, false);
  assert.equal((await r.run({ k: "kv_get", id: "e", key: "" })).ok, false);
  const priv = createCommandRunner({ win: win(), storage: mockStorage({ throwAll: true }) });
  assert.equal((await priv.run({ k: "kv_get", id: "p", key: "k" })).ok, false);
  const noLs = createCommandRunner({ win: { get localStorage() { throw new Error("SecurityError"); } } });
  assert.equal((await noLs.run({ k: "kv_set", id: "n", key: "k", value: "v" })).ok, false);
});

test("db put/get/list/del with lazy store creation + allowlist + unavailable", async () => {
  const idb = mockIndexedDb();
  const r = createCommandRunner({ win: win(), idb });
  const [p1, p2] = await Promise.all([
    r.run({ k: "db_put", id: "1", store: "notes", key: "b", value: "B" }),
    r.run({ k: "db_put", id: "2", store: "todos", key: "a", value: "A" }),
  ]);
  assert.equal(p1.ok && p2.ok, true);
  await r.run({ k: "db_put", id: "3", store: "notes", key: "a", value: "AA" });
  assert.deepEqual(await r.run({ k: "db_get", id: "4", store: "notes", key: "a" }), { kind: "db", id: "4", value: "AA", checked: false, ok: true, status: 0 });
  assert.equal((await r.run({ k: "db_list", id: "5", store: "notes" })).value, '["a","b"]');
  assert.equal((await r.run({ k: "db_del", id: "6", store: "notes", key: "a" })).ok, true);
  assert.equal((await r.run({ k: "db_get", id: "7", store: "notes", key: "a" })).ok, false);
  assert.equal((await r.run({ k: "db_get", id: "8", store: "todos", key: "a" })).value, "A");
  assert.equal(idb.dbs.get("sal_app_db").stores.size, 2);
  assert.equal((await r.run({ k: "db_put", id: "9", store: "bad store!", key: "a", value: "x" })).ok, false);
  assert.equal((await r.run({ k: "db_list", id: "10", store: "../x" })).ok, false);
  const none = createCommandRunner({ win: {} });
  assert.equal((await none.run({ k: "db_get", id: "n", store: "s", key: "k" })).ok, false);
});

test("http_fetch same-origin ok; external/javascript/file/data blocked; caps", async () => {
  const f = mockFetch({
    "https://app.example/api/x": { status: 200, body: "hello" },
    "https://app.example/api/post": (init) => ({ status: 201, body: `${init.method}:${init.body}` }),
    "https://app.example/big": { status: 200, body: "x".repeat(100), headers: { "content-length": "100" } },
    "https://app.example/redir": { status: 200, body: "evil", finalUrl: "https://evil.example/" },
    "https://api.partner.example/v": { status: 200, body: "partner" },
  });
  const r = createCommandRunner({ win: win(), fetchImpl: f, maxResponseBytes: 50 });
  assert.deepEqual(await r.run({ k: "http_fetch", id: "h", method: "GET", url: "/api/x" }), { kind: "http", id: "h", value: "hello", checked: false, ok: true, status: 200 });
  assert.equal(f.calls[0].init.credentials, "same-origin");
  const post = await r.run({ k: "http_fetch", id: "p", method: "post", url: "/api/post", body: '{"a":1}' });
  assert.equal(post.value, 'POST:{"a":1}');
  assert.equal(post.status, 201);
  assert.equal(f.calls[1].init.headers["content-type"], "application/json");
  const before = f.calls.length;
  for (const url of ["https://evil.example/", "//evil.example/x", "javascript:alert(1)", "file:///etc/passwd", "data:text/html,hi", "/a\r\nb", "https://u:p@app.example/"]) {
    assert.equal((await r.run({ k: "http_fetch", id: "x", method: "GET", url })).ok, false, url);
  }
  assert.equal(f.calls.length, before, "blocked URLs never reach fetch");
  assert.equal((await r.run({ k: "http_fetch", id: "m", method: "PATCH", url: "/api/x" })).ok, false);
  assert.equal((await r.run({ k: "http_fetch", id: "b", method: "GET", url: "/big" })).ok, false, "size cap");
  assert.equal((await r.run({ k: "http_fetch", id: "r", method: "GET", url: "/redir" })).ok, false, "off-origin redirect");
  const allow = createCommandRunner({ win: win(), fetchImpl: f, allowedOrigins: ["https://api.partner.example"] });
  const pr = await allow.run({ k: "http_fetch", id: "o", method: "GET", url: "https://api.partner.example/v" });
  assert.equal(pr.value, "partner");
  assert.equal(f.calls.at(-1).init.credentials, "omit");
  assert.equal(resolveFetchUrl("https://x.example/", { baseHref: "https://app.example/", allowExternalFetch: true }).origin, "https://x.example");
  assert.equal(resolveFetchUrl("javascript:1", { baseHref: "https://app.example/", allowExternalFetch: true }), null);
});
