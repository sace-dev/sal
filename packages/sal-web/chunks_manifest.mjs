// Logical chunk names -> `{ wasm, bridge }` hrefs for the sal-web chunk loader, from an inline
// `chunks` map and/or a `web-manifest.json` (`sal build --target web`) fetched once, on demand.
// Chunk URLs are restricted to relative or same-origin http(s) URLs.

const CONTROL_RE = /[\u0000-\u001f\u007f]/;
const MODULE_RE = /\.m?js(?:[?#].*)?$/i;

/** Resolve a chunk URL; only relative or same-origin `http(s)` URLs are allowed (else `null`). */
export function resolveChunkUrl(url, baseHref) {
  if (typeof url !== "string" || url.length === 0 || url.length > 2048) return null;
  if (CONTROL_RE.test(url) || url.includes("\\")) return null;
  try {
    const base = new URL(baseHref || "http://localhost/");
    const u = new URL(url, base);
    if (u.protocol !== "http:" && u.protocol !== "https:") return null;
    if (u.origin !== base.origin || u.username || u.password) return null;
    return u.href;
  } catch {
    return null;
  }
}

/** `.mjs` / `.js` chunks are ES modules; everything else is WebAssembly. */
export function isModuleChunk(url) {
  return MODULE_RE.test(url);
}

/** Share one promise per key; a rejected promise is evicted so later calls retry. */
export function memo(map, key, make) {
  let p = map.get(key);
  if (!p) {
    p = make();
    map.set(key, p);
    p.catch(() => { if (map.get(key) === p) map.delete(key); });
  }
  return p;
}

const NAME_RE = /^[A-Za-z0-9_-]{1,64}$/;

/** `{ wasm, bridge | loader }` -> resolved hrefs; an unsafe wasm or bridge URL drops the entry. */
function entryOf(raw, baseHref, resolve) {
  if (!raw || typeof raw !== "object") return null;
  const wasm = resolve(raw.wasm, baseHref);
  const b = raw.bridge ?? raw.loader;
  if (!wasm || (b != null && typeof b !== "string")) return null;
  const bridge = typeof b === "string" && b !== "" ? resolve(b, baseHref) : null;
  if (typeof b === "string" && b !== "" && bridge === null) return null;
  return { wasm, bridge };
}

/**
 * `createChunkTable({ chunks, manifestUrl, base, resolve, fetchJson })` returns `{ active, lookup }`.
 * `lookup(nameOrUrl)` resolves a logical name (inline map first, then the manifest) or a wasm href
 * listed in either to `{ wasm, bridge }`, else `null`. A failed manifest fetch rejects and is retried.
 */
export function createChunkTable({ chunks, manifestUrl, base, resolve, fetchJson }) {
  const byName = new Map(), byWasm = new Map();
  const add = (map, baseHref) => {
    if (!map || typeof map !== "object") return;
    for (const [name, raw] of Object.entries(map)) {
      if (!NAME_RE.test(name) || byName.has(name)) continue;
      const e = entryOf(raw, baseHref, resolve);
      if (!e) continue;
      byName.set(name, e);
      if (!byWasm.has(e.wasm)) byWasm.set(e.wasm, e);
    }
  };
  const hasManifest = typeof manifestUrl === "string" && manifestUrl !== "";
  let inlined = false, manifest = null;
  function loadManifest() {
    if (!hasManifest) return Promise.resolve();
    if (manifest) return manifest;
    const href = resolve(manifestUrl, base());
    if (!href) return Promise.reject(new Error(`Refusing unsafe manifest URL: ${manifestUrl.slice(0, 200)}`));
    manifest = Promise.resolve().then(() => fetchJson(href)).then((doc) => add(doc?.chunks, href));
    manifest.catch(() => { manifest = null; });
    return manifest;
  }
  return {
    active: hasManifest || (chunks !== null && typeof chunks === "object"),
    async lookup(nameOrUrl) {
      if (!inlined) { inlined = true; add(chunks, base()); }
      if (typeof nameOrUrl !== "string") return null;
      if (!byName.has(nameOrUrl)) await loadManifest();
      const hit = byName.get(nameOrUrl);
      if (hit) return hit;
      const href = resolve(nameOrUrl, base());
      return href ? byWasm.get(href) ?? null : null;
    },
  };
}
