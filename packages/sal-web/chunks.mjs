// Lazy, deduplicating WASM / ES-module chunk loader for sal-ui/v1 islands. Zero deps, ES2022.
// Chunk URLs are restricted to relative or same-origin http(s) URLs.

import { createChunkTable, isModuleChunk, memo, resolveChunkUrl } from "./chunks_manifest.mjs";

export { isModuleChunk, resolveChunkUrl } from "./chunks_manifest.mjs";

/**
 * `loadWasmChunk(urlOrName, extraImports)` shares one in-flight promise per wasm href and caches
 * `{ instance, module, exports }`. A chunk with a `.wasm.mjs` bridge (inline `chunks` map or
 * `manifestUrl` -> `web-manifest.json`) instantiates via the bridge's `instantiateSal(bytes)`;
 * otherwise `instantiateImpl` (`WebAssembly`-like object or `(bytes, imports) => result`) streams
 * with an `arrayBuffer()` fallback. Custom `extraImports` bypass the shared cache.
 */
export function createChunkLoader(options = {}) {
  const {
    fetchImpl = globalThis.fetch?.bind(globalThis), instantiateImpl = globalThis.WebAssembly,
    importImpl = (href) => import(href), imports = {}, baseHref, chunks = null, manifestUrl,
  } = options;
  const base = () => baseHref ?? globalThis.location?.href ?? "http://localhost/";
  const wasm = new Map(), modules = new Map(), bytes = new Map(), prefetched = new Set();
  const resolve = (url) => {
    const href = resolveChunkUrl(url, base());
    if (!href) throw new Error(`Refusing unsafe chunk URL: ${String(url).slice(0, 200)}`);
    return href;
  };
  async function fetchOk(href) {
    if (typeof fetchImpl !== "function") throw new Error("fetch unavailable for chunk loading");
    const resp = await fetchImpl(href, { credentials: "same-origin" });
    if (!resp || !resp.ok) throw new Error(`Failed to fetch chunk (${resp?.status ?? 0}): ${href}`);
    return resp;
  }
  const table = createChunkTable({ chunks, manifestUrl, base, resolve: resolveChunkUrl, fetchJson: async (h) => (await fetchOk(h)).json() });
  const takeWarm = (href) => { const warm = bytes.get(href); bytes.delete(href); return warm; }; // release prefetched bytes
  async function raw(href, imp) {
    const fromBytes = (buf) => (typeof instantiateImpl === "function" ? instantiateImpl(buf, imp) : instantiateImpl.instantiate(buf, imp));
    const warm = takeWarm(href);
    if (warm) return fromBytes(await warm);
    const resp = await fetchOk(href);
    if (typeof instantiateImpl?.instantiateStreaming === "function" && typeof resp.clone === "function") {
      try { return await instantiateImpl.instantiateStreaming(resp.clone(), imp); } catch { /* wrong MIME: use bytes */ }
    }
    return fromBytes(await resp.arrayBuffer());
  }
  async function viaBridge({ wasm: href, bridge }, imp) {
    const buf = takeWarm(href) ?? fetchOk(href).then((r) => r.arrayBuffer());
    const [mod, ab] = await Promise.all([loadModuleChunk(bridge), buf]);
    if (typeof mod?.instantiateSal !== "function") throw new Error(`${bridge} does not export instantiateSal`);
    return mod.instantiateSal(new Uint8Array(ab), imp);
  }
  async function instantiate(entry, extra) {
    const imp = { ...imports, ...extra };
    const res = entry.bridge ? await viaBridge(entry, imp) : await raw(entry.wasm, imp);
    const instance = res.instance ?? res;
    return { instance, module: res.module ?? null, exports: res.exports ?? instance.exports };
  }
  function loadEntry(entry, extra) {
    if (extra && typeof extra === "object" && Object.keys(extra).length > 0) return instantiate(entry, extra);
    return memo(wasm, entry.wasm, () => instantiate(entry, extra));
  }
  function loadWasmChunk(url, extraImports = {}) {
    if (!table.active) return loadEntry({ wasm: resolve(url), bridge: null }, extraImports);
    return table.lookup(url).then((e) => loadEntry(e ?? { wasm: resolve(url), bridge: null }, extraImports));
  }
  function loadModuleChunk(url) {
    const href = resolve(url);
    return memo(modules, href, () => Promise.resolve().then(() => importImpl(href)));
  }
  const loadChunk = (url, extraImports) => (isModuleChunk(url) ? loadModuleChunk(url) : loadWasmChunk(url, extraImports));
  const known = (href) => Boolean(href && (wasm.has(href) || modules.has(href)));
  /** Warm once per URL without instantiating WASM or executing a module; resolves `true`/`false`. */
  async function prefetchChunk(url) {
    let href = null;
    try {
      const entry = table.active ? await table.lookup(url) : null;
      href = entry?.wasm ?? resolveChunkUrl(url, base());
      if (!href) return false;
      if (prefetched.has(href) || known(href)) return true;
      prefetched.add(href);
      if (isModuleChunk(href)) await fetchOk(href); // HTTP-cache warmup only; never `import()` it
      else await memo(bytes, href, () => fetchOk(href).then((r) => r.arrayBuffer()));
      return true;
    } catch {
      if (href) prefetched.delete(href);
      return false;
    }
  }
  function evictChunk(url) {
    const href = resolveChunkUrl(url, base());
    if (!href) return false;
    return [wasm, modules, bytes, prefetched].map((m) => m.delete(href)).some(Boolean);
  }
  const has = (url) => known(resolveChunkUrl(url, base()));
  return { loadWasmChunk, loadModuleChunk, loadChunk, prefetchChunk, evictChunk, has, lookupChunk: (n) => table.lookup(n) };
}
