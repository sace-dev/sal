// Island registry helpers + built-in islands (zero app-specific JS). Zero deps, ES2022.

/** Built-in island kinds, resolved lazily when no handler is registered under the same name. */
export const BUILTIN_ISLANDS = Object.freeze({
  "sal-gpu": async () => (await import("./gpu.mjs")).mountSalGpu,
});

/** A `chunk` holding JSON config (`{...}`) is island props, never a chunk URL or identity. */
export const isConfigChunk = (chunk) => typeof chunk === "string" && /^\s*\{/.test(chunk);

/** A mounter returns `() => void` or `{ update?(node), unmount? | cleanup? | destroy? }`. */
export function toHandle(result) {
  if (typeof result === "function") return { cleanup: result, update: null };
  if (!result || typeof result !== "object") return { cleanup: null, update: null };
  const stop = ["unmount", "cleanup", "destroy"].find((m) => typeof result[m] === "function");
  return {
    cleanup: stop ? () => result[stop]() : null,
    update: typeof result.update === "function" ? (node) => result.update(node) : null,
  };
}

export function safeCall(fn, onError) {
  if (typeof fn !== "function") return;
  try {
    const out = fn();
    if (out && typeof out.then === "function") out.then(null, (err) => onError?.(err));
  } catch (err) { onError?.(err); }
}
