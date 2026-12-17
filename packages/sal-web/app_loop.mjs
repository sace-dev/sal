// Re-entrancy-safe SAL event loop + sal-ui/v1 frame/event codecs used by `app.mjs`.
// Every host event goes through one FIFO queue drained by a single pump, so WASM is never
// re-entered while a `salAppInit` / `salAppEvent` call is on the stack.

const EVENT_KINDS = new Set([
  "click", "input", "toggle", "submit", "route", "kv", "db", "http", "cookie", "clipboard", "timer",
  "key", "close", "ws", "sse",
]);
const MAX_EVENTS_PER_PUMP = 256;
/** Backpressure: events arriving while this many are queued are dropped (a runaway socket cannot OOM the tab). */
export const MAX_QUEUE_LEN = 512;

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
 * setState(s), stop(), trapped, appState }`. `applyFrame(raw)` runs while the pump flag is held, so any
 * `dispatch` it triggers is queued instead of re-entering SAL. A 2-arg `salAppEvent(state, eventJson)`
 * gets the last `frame.state` (pure-functional threading); 1-arg apps get `salAppEvent(eventJson)`.
 * Past `MAX_QUEUE_LEN` queued events `dispatch` returns `false` (and reports once per burst).
 * A `WebAssembly.RuntimeError` (trap) stops the loop for good (`trapped === true`).
 */
export function createEventLoop({ sal, applyFrame, onError, setTimeoutImpl = globalThis.setTimeout }) {
  const queue = [];
  const state = { pumping: false, scheduled: false, stopped: false, trapped: false, dropping: false, appState: "" };
  const Trap = globalThis.WebAssembly?.RuntimeError;

  function call(fn, ...args) {
    if (state.stopped) return;
    state.pumping = true;
    try {
      applyFrame(fn.apply(sal, args));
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
      const payload = JSON.stringify(queue.shift());
      if (sal.salAppEvent.length >= 2) call(sal.salAppEvent, state.appState, payload);
      else call(sal.salAppEvent, payload);
    }
    if (queue.length === 0) state.dropping = false;
  }

  function dispatch(ev) {
    const norm = normalizeEvent(ev);
    if (!norm || state.stopped) return false;
    if (queue.length >= MAX_QUEUE_LEN) {
      if (!state.dropping) {
        state.dropping = true; // report once per burst
        onError(new Error(`sal-web: event queue full (${MAX_QUEUE_LEN}); dropping events`));
      }
      return false;
    }
    queue.push(norm);
    if (!state.pumping && !state.scheduled) pump();
    return true;
  }

  return {
    dispatch,
    init(path) { call(sal.salAppInit, path); pump(); },
    setState(s) { if (typeof s === "string") state.appState = s; },
    stop() { state.stopped = true; queue.length = 0; },
    get trapped() { return state.trapped; },
    get appState() { return state.appState; },
  };
}
