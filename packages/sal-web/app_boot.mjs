// Boot helpers for `app.mjs`: document-relative URL resolution, SAL bridge loading, chunk
// loader / island registry selection. Zero dependencies, strict ES2022.

import { createChunkLoader, createIslandRegistry } from "./islands.mjs";

/** The document base (`doc.baseURI`, else `win.location.href`) when it is a valid absolute URL. */
export function baseHref(doc, win) {
  for (const candidate of [doc?.baseURI, win?.location?.href]) {
    if (typeof candidate !== "string" || candidate === "") continue;
    try { return new URL(candidate).href; } catch { /* not absolute: try the next one */ }
  }
  return null;
}

/** Resolve `url` against the document base (not against this module's own URL). */
export function resolveAgainst(url, base) {
  if (base === null) return url;
  try { return new URL(url, base).href; } catch { return url; }
}

/** Find exact `name` or a unique SAL-namespaced `<ns>::<name>` function export. */
function findSalExport(raw, name) {
  if (!raw || typeof raw !== "object") return null;
  if (typeof raw[name] === "function") return raw[name];
  const suffix = `::${name}`;
  const hits = Object.keys(raw).filter((k) => k.endsWith(suffix) && typeof raw[k] === "function");
  if (hits.length > 1) throw new Error(`Ambiguous SAL app exports for ${name}: ${hits.join(", ")}`);
  return hits.length === 1 ? raw[hits[0]] : null;
}

/** Normalize a SAL export bag so namespaced `<ns>::salAppInit`/`salAppEvent` work transparently. */
export function resolveSalApp(raw) {
  const salAppInit = findSalExport(raw, "salAppInit");
  const salAppEvent = findSalExport(raw, "salAppEvent");
  if (!salAppInit || !salAppEvent) throw new Error("SAL app must export salAppInit and salAppEvent");
  if (raw.salAppInit === salAppInit && raw.salAppEvent === salAppEvent) return raw;
  return Object.assign(Object.create(null), raw, { salAppInit, salAppEvent });
}

/**
 * Fetch + instantiate the SAL app through its generated `.wasm.mjs` bridge. Relative `wasmUrl` /
 * `bridgeUrl` resolve against the page, so `./app.wasm.mjs` never becomes `/sal-web/app.wasm.mjs`.
 */
export async function loadSal({ wasmUrl, bridgeUrl, fetchImpl, importImpl, wasmImports, base }) {
  if (typeof wasmUrl !== "string" || wasmUrl === "") throw new Error("mountSalApp requires sal or wasmUrl");
  const wasm = resolveAgainst(wasmUrl, base);
  const bridge = resolveAgainst(bridgeUrl ?? `${wasmUrl}.mjs`, base);
  const [mod, resp] = await Promise.all([importImpl(bridge), fetchImpl(wasm, { credentials: "same-origin" })]);
  if (!resp || !resp.ok) throw new Error(`Failed to fetch SAL WASM (${resp?.status ?? 0}): ${wasm}`);
  if (typeof mod?.instantiateSal !== "function") throw new Error(`${bridge} does not export instantiateSal`);
  const loaded = await mod.instantiateSal(new Uint8Array(await resp.arrayBuffer()), wasmImports);
  return loaded.exports ?? loaded;
}

/** `options.chunks` is a loader (has `loadWasmChunk`) or a `{ name: { wasm, bridge } }` map. */
export function chunkLoaderFor(options, fetchImpl, importImpl, base) {
  const given = options.chunks;
  if (given && typeof given.loadWasmChunk === "function") return given;
  return createChunkLoader({
    fetchImpl, importImpl, baseHref: base ?? undefined,
    chunks: given && typeof given === "object" ? given : null, manifestUrl: options.manifestUrl,
  });
}

export function asRegistry(islands, chunks, onError) {
  if (islands && typeof islands.mount === "function" && typeof islands.register === "function") return islands;
  return createIslandRegistry(islands ?? {}, { chunkLoader: chunks, onError });
}

export function locationPath(win) {
  try { return `${win.location.pathname}${win.location.search}`; } catch { return "/"; }
}
