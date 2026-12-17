// Shared mocks for the sal-web command/island/app tests (zero npm deps).
export const tick = () => new Promise((r) => setTimeout(r, 0));
export const settle = async (n = 5) => { for (let i = 0; i < n; i += 1) await tick(); };
export const win = (href = "https://app.example/home") => ({ location: new URL(href) });

export function mockStorage({ quota = Infinity, throwAll = false } = {}) {
  const m = new Map();
  const guard = () => { if (throwAll) throw new Error("SecurityError"); };
  return {
    map: m,
    getItem: (k) => { guard(); return m.has(k) ? m.get(k) : null; },
    setItem: (k, v) => { guard(); if (m.size >= quota) throw new Error("QuotaExceededError"); m.set(k, String(v)); },
    removeItem: (k) => { guard(); m.delete(k); },
  };
}

export function mockIndexedDb() {
  const dbs = new Map();
  const later = (fn) => setTimeout(fn, 0);
  const request = (fn) => { const r = {}; later(() => { try { r.result = fn(); r.onsuccess?.(); } catch (e) { r.error = e; r.onerror?.(); } }); return r; };
  function makeDb(rec) {
    return {
      get version() { return rec.version; },
      objectStoreNames: { contains: (s) => rec.stores.has(s) },
      createObjectStore: (s) => { rec.stores.set(s, new Map()); },
      close: () => { rec.closed += 1; },
      transaction(store, mode) {
        if (!rec.stores.has(store)) throw new Error("NotFoundError");
        const tx = {};
        const data = rec.stores.get(store);
        const op = (fn, write) => { if (write && mode !== "readwrite") throw new Error("ReadOnlyError"); const r = request(fn); later(() => later(() => tx.oncomplete?.())); return r; };
        tx.objectStore = () => ({
          get: (k) => op(() => data.get(k)),
          put: (v, k) => op(() => { data.set(k, v); return k; }, true),
          delete: (k) => op(() => { data.delete(k); }, true),
          getAllKeys: () => op(() => [...data.keys()].sort()),
        });
        return tx;
      },
    };
  }
  return {
    dbs,
    open(name, version) {
      const r = {};
      later(() => {
        const rec = dbs.get(name) ?? { version: 0, stores: new Map(), closed: 0 };
        dbs.set(name, rec);
        const want = version ?? Math.max(rec.version, 1);
        r.result = makeDb(rec);
        if (want > rec.version) { rec.version = want; r.onupgradeneeded?.(); }
        r.onsuccess?.();
      });
      return r;
    },
  };
}

export function mockFetch(routes) {
  const calls = [];
  const fn = async (url, init = {}) => {
    calls.push({ url, init });
    const h = routes[url];
    if (!h) return { ok: false, status: 404, url, text: async () => "nf", headers: new Map() };
    const { status = 200, body = "", headers = {}, finalUrl = url } = typeof h === "function" ? h(init) : h;
    return { ok: status >= 200 && status < 300, status, url: finalUrl, headers: new Map(Object.entries(headers)), text: async () => body, arrayBuffer: async () => new TextEncoder().encode(body).buffer };
  };
  fn.calls = calls;
  return fn;
}
