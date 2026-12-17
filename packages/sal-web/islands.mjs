// Island registry for sal-ui/v1 `island` nodes (+ re-exported lazy chunk loader). Zero deps, ES2022.

import { isModuleChunk } from "./chunks.mjs";

export { createChunkLoader, isModuleChunk, resolveChunkUrl } from "./chunks.mjs";

const ISLAND_NAME_RE = /^[A-Za-z0-9_-]{1,64}$/;

/** A mounter returns `() => void` or `{ update?(node), unmount? | cleanup? | destroy? }`. */
function toHandle(result) {
  if (typeof result === "function") return { cleanup: result, update: null };
  if (!result || typeof result !== "object") return { cleanup: null, update: null };
  const stop = ["unmount", "cleanup", "destroy"].find((m) => typeof result[m] === "function");
  return {
    cleanup: stop ? () => result[stop]() : null,
    update: typeof result.update === "function" ? (node) => result.update(node) : null,
  };
}

function safeCall(fn, onError) {
  if (typeof fn !== "function") return;
  try { fn(); } catch (err) { onError?.(err); }
}

/**
 * `mount(el, { island, chunk, id, value })` resolves the mounter (a registered handler, else the
 * `.mjs` chunk's `mount` / `default` export), awaits it and keeps the handle it returns (a cleanup
 * function or `{ update?(node), unmount? | cleanup? | destroy? }`). `update(el, node)` forwards new
 * props to a kept island (the latest one is replayed once a pending mount settles). `unmount(el)` runs
 * the cleanup exactly once, even when it races a still-pending mount, so islands never leak.
 */
export function createIslandRegistry(initialHandlers = {}, options = {}) {
  const { chunkLoader = null, onError = null } = options;
  const handlers = new Map();
  const live = new Map(); // el -> { cancelled, cleanup, update, pending, next }

  function register(name, mountFn) {
    if (typeof name !== "string" || !ISLAND_NAME_RE.test(name)) throw new Error(`Invalid island name: ${name}`);
    if (typeof mountFn !== "function") throw new Error(`Island mounter for ${name} must be a function`);
    handlers.set(name, mountFn);
  }
  for (const [name, fn] of Object.entries(initialHandlers ?? {})) register(name, fn);

  function unmount(el) {
    const token = live.get(el);
    if (!token) return false;
    live.delete(el);
    token.cancelled = true;
    const { cleanup } = token;
    token.cleanup = null;
    safeCall(cleanup, onError);
    return true;
  }

  async function resolveMounter(spec) {
    const handler = handlers.get(spec.island);
    let chunk = null;
    if (typeof spec.chunk === "string" && spec.chunk !== "") {
      if (!chunkLoader) throw new Error("Island chunk requested without a chunk loader");
      chunk = isModuleChunk(spec.chunk)
        ? await chunkLoader.loadModuleChunk(spec.chunk)
        : await chunkLoader.loadWasmChunk(spec.chunk);
    }
    if (handler) return { fn: handler, chunk };
    const fromModule = chunk && (typeof chunk.mount === "function" ? chunk.mount : chunk.default);
    if (typeof fromModule === "function") return { fn: fromModule, chunk };
    throw new Error(`No island mounter registered for: ${String(spec.island)}`);
  }

  async function mount(el, spec = {}) {
    unmount(el);
    const token = { cancelled: false, cleanup: null, update: null, pending: true, next: null };
    live.set(el, token);
    try {
      const { fn, chunk } = await resolveMounter(spec);
      if (token.cancelled) return false;
      const ctx = { island: spec.island, chunk: spec.chunk, id: spec.id ?? "", value: spec.value ?? "", module: chunk, exports: chunk?.exports };
      const handle = toHandle(await fn(el, ctx));
      if (token.cancelled) { safeCall(handle.cleanup, onError); return false; }
      Object.assign(token, handle, { pending: false });
      const next = token.next;
      token.next = null;
      if (next !== null) update(el, next);
      return true;
    } catch (err) {
      if (live.get(el) === token) live.delete(el);
      onError?.(err);
      return false;
    }
  }

  function update(el, node) {
    const token = live.get(el);
    if (!token) return false;
    if (token.pending) { token.next = node; return true; }
    safeCall(token.update && (() => token.update(node)), onError);
    return token.update !== null;
  }

  return {
    register,
    unregister: (name) => handlers.delete(name),
    has: (name) => handlers.has(name),
    mount,
    update,
    unmount,
    unmountAll() { for (const el of [...live.keys()]) unmount(el); },
    get size() { return live.size; },
  };
}
