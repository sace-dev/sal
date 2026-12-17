// Re-entrancy-safe SAL event loop + sal-ui/v1 frame/event codecs used by `app.mjs`.
// Every host event goes through one FIFO queue drained by a single pump, so WASM is never
// re-entered while a `salAppInit` / `salAppEvent` call is on the stack.

const EVENT_KINDS = new Set([
  "click", "input", "toggle", "submit", "route", "kv", "db", "http", "cookie", "clipboard", "timer",
]);
const MAX_EVENTS_PER_PUMP = 256;

/** Normalize to an exact `SalEvent`; `null` for unknown kinds (the SAL decoder fails closed on them). */
export function normalizeEvent(ev) {
  if (!ev || typeof ev !== "object" || !EVENT_KINDS.has(ev.kind)) return null;
  return {
    kind: ev.kind,
    id: typeof ev.id === "string" ? ev.id : String(ev.id ?? ""),
    value: typeof ev.value === "string" ? ev.value : String(ev.value ?? ""),
    checked: ev.checked === true,
    ok: ev.ok !== false,
    status: Number.isInteger(ev.status) ? ev.status : 0,
  };
}

/** Parse a `SalFrame` (`v === 1`); `""` / `null` means "no change". Throws on malformed frames. */
export function parseFrame(raw) {
  if (raw === "" || raw === null || raw === undefined) return null;
  const frame = typeof raw === "string" ? JSON.parse(raw) : raw;
  if (!frame || typeof frame !== "object" || frame.v !== 1) throw new Error("SalFrame: expected v === 1");
  if (!frame.tree || typeof frame.tree !== "object") throw new Error("SalFrame: missing tree");
  if (frame.cmds !== undefined && !Array.isArray(frame.cmds)) throw new Error("SalFrame: cmds must be an array");
  return frame;
}

/**
 * `createEventLoop({ sal, applyFrame, onError, setTimeoutImpl })` returns `{ init(path), dispatch(ev),
 * stop(), trapped }`. `applyFrame(raw)` runs while the pump flag is held, so any `dispatch` it triggers
 * (sync DOM events, router callbacks) is queued instead of re-entering SAL. A `WebAssembly.RuntimeError`
 * (trap) leaves the WASM heap in an unknown state, so it stops the loop for good (`trapped === true`).
 */
export function createEventLoop({ sal, applyFrame, onError, setTimeoutImpl = globalThis.setTimeout }) {
  const queue = [];
  const state = { pumping: false, scheduled: false, stopped: false, trapped: false };
  const Trap = globalThis.WebAssembly?.RuntimeError;

  function call(fn, arg) {
    if (state.stopped) return;
    state.pumping = true;
    try {
      applyFrame(fn.call(sal, arg));
    } catch (err) {
      if (typeof Trap === "function" && err instanceof Trap) {
        state.trapped = true;
        state.stopped = true;
        queue.length = 0;
      }
      onError(err);
    } finally {
      state.pumping = false;
    }
  }

  function schedule() {
    if (state.scheduled || state.stopped) return;
    state.scheduled = true;
    setTimeoutImpl(pump, 0);
  }

  function pump() {
    state.scheduled = false;
    let budget = MAX_EVENTS_PER_PUMP;
    while (queue.length > 0 && !state.stopped && !state.pumping) {
      if (budget-- <= 0) { schedule(); return; } // yield to the browser on event storms
      call(sal.salAppEvent, JSON.stringify(queue.shift()));
    }
  }

  function dispatch(ev) {
    const norm = normalizeEvent(ev);
    if (!norm || state.stopped) return false;
    queue.push(norm);
    if (!state.pumping && !state.scheduled) pump();
    return true;
  }

  return {
    dispatch,
    init(path) { call(sal.salAppInit, path); pump(); },
    stop() { state.stopped = true; queue.length = 0; },
    get trapped() { return state.trapped; },
  };
}
