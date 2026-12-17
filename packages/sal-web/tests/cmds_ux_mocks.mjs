// Tiny DOM / window / socket fakes for the UX, shortcut and realtime command tests (zero npm deps).
export const selectors = [];

/** Fake element: attributes, children, `querySelectorAll` for `[attr]`, `[a],[b]` and tag selectors. */
export function el(tag, attrs = {}) {
  const a = new Map(Object.entries(attrs));
  const e = {
    tagName: tag.toUpperCase(), children: [], focused: 0, scrolled: [], attrs: a,
    getAttribute: (k) => (a.has(k) ? a.get(k) : null),
    setAttribute: (k, v) => { a.set(k, String(v)); },
    focus() { e.focused += 1; },
    scrollIntoView(o) { e.scrolled.push(o); },
    appendChild(c) { e.children.push(c); return c; },
    querySelectorAll(sel) {
      selectors.push(sel);
      const tests = sel.split(",").map((s) => (s.startsWith("[") ? (n) => n.attrs.has(s.slice(1, -1)) : (n) => n.tagName === s.toUpperCase()));
      const out = [];
      const walk = (n) => { for (const c of n.children) { if (tests.some((t) => t(c))) out.push(c); walk(c); } };
      walk(e);
      return out;
    },
  };
  return e;
}

export function fakeDoc() {
  const documentElement = el("html"), head = el("head"), body = el("body");
  documentElement.appendChild(head);
  documentElement.appendChild(body);
  return { documentElement, head, body, title: "", createElement: (t) => el(t), querySelectorAll: (s) => documentElement.querySelectorAll(s) };
}

/** Fake window with `keydown` listener bookkeeping, `scrollTo` and `matchMedia`. */
export function fakeWin(href = "https://app.example/home", { light = false } = {}) {
  const listeners = new Map(), scrolls = [];
  return {
    location: new URL(href), listeners, scrolls,
    addEventListener: (t, fn) => { listeners.set(t, [...(listeners.get(t) ?? []), fn]); },
    removeEventListener: (t, fn) => { listeners.set(t, (listeners.get(t) ?? []).filter((f) => f !== fn)); },
    fire(t, e) { for (const fn of listeners.get(t) ?? []) fn(e); },
    count: (t) => (listeners.get(t) ?? []).length,
    scrollTo: (o) => scrolls.push(o),
    matchMedia: (q) => ({ matches: q === "(prefers-color-scheme: light)" && light }),
  };
}

/** Manual timers: `fire(handle)` runs one, `pending` lists live handles. */
export function fakeTimers() {
  let next = 1;
  const live = new Map();
  return {
    live,
    setTimeoutImpl: (fn, ms) => { const h = next++; live.set(h, { fn, ms }); return h; },
    clearTimeoutImpl: (h) => { live.delete(h); },
    fireAll() { for (const [h, t] of [...live]) { live.delete(h); t.fn(); } },
  };
}

/** Fake `WebSocket` / `EventSource` constructor recording instances. */
export function fakeSocketClass() {
  const instances = [];
  class FakeSocket {
    constructor(url, init) {
      this.url = url; this.init = init; this.readyState = 0; this.sent = []; this.closed = 0; this.ls = new Map();
      instances.push(this);
    }
    addEventListener(t, fn) { this.ls.set(t, [...(this.ls.get(t) ?? []), fn]); }
    fire(t, e = {}) { for (const fn of this.ls.get(t) ?? []) fn(e); }
    open() { this.readyState = 1; this.fire("open"); }
    send(v) { this.sent.push(v); }
    close() { this.closed += 1; this.readyState = 3; }
  }
  FakeSocket.instances = instances;
  return FakeSocket;
}
