// Scroll memory for the sal-web SPA router: one `{ x, y }` per history entry (tagged with a
// `{ __salIdx: N }` state token) plus exact-`id` `#hash` anchors. Zero dependencies, ES2022.

/** Most history entries whose scroll position is remembered (oldest evicted first). */
export const SCROLL_SLOTS = 64;

/**
 * Scroll the element whose `id` exactly equals the (percent-decoded) `#hash` into view. Uses
 * `getElementById` only, never a CSS selector, so hostile hashes cannot inject selectors.
 * Returns `true` when an element was scrolled to.
 */
export function scrollToHash(doc, hash) {
  if (typeof hash !== "string" || hash.length > 2048) return false;
  let id = hash.startsWith("#") ? hash.slice(1) : hash;
  if (id === "") return false;
  try { id = decodeURIComponent(id); } catch { /* keep raw */ }
  const target = typeof doc?.getElementById === "function" ? doc.getElementById(id) : null;
  if (target == null || typeof target.scrollIntoView !== "function") return false;
  target.scrollIntoView();
  return true;
}

const idxOf = (state) => {
  const i = state !== null && typeof state === "object" ? state.__salIdx : undefined;
  return Number.isSafeInteger(i) && i >= 0 ? i : null;
};
const num = (v) => (Number.isFinite(v) ? v : 0);

/**
 * createScrollMemory(win, doc, enabled) -> { pushState, replaceState, afterNavigate, onPop, destroy }.
 * Tags the current entry on creation (when untagged) and switches `history.scrollRestoration`
 * to `"manual"` while `enabled`, restoring the previous mode on `destroy()`.
 */
export function createScrollMemory(win, doc, enabled) {
  const hist = win.history;
  const saved = new Map();
  const here = () => { const l = win.location; return l.pathname + l.search + l.hash; };
  const token = (state, i) => ({ ...(state !== null && typeof state === "object" ? state : {}), sal: 1, __salIdx: i });
  let cur = idxOf(hist.state);
  if (cur === null) {
    cur = 0;
    if (enabled) hist.replaceState(token(hist.state, cur), "", here());
  }
  let seq = cur;
  const prevMode = hist.scrollRestoration;
  if (enabled && typeof prevMode === "string") hist.scrollRestoration = "manual";
  const save = (i) => {
    saved.delete(i);
    saved.set(i, { x: num(win.scrollX ?? 0), y: num(win.scrollY ?? 0) });
    if (saved.size > SCROLL_SLOTS) saved.delete(saved.keys().next().value);
  };
  const scrollTo = (x, y) => { if (typeof win.scrollTo === "function") win.scrollTo(x, y); };
  return {
    saved,
    /** Forward navigation: remember where we were, then write a new tagged entry. */
    pushState(url) {
      save(cur);
      seq += 1;
      cur = seq;
      hist.pushState(token(null, cur), "", url);
    },
    replaceState(url) {
      saved.delete(cur);
      hist.replaceState(token(null, cur), "", url);
    },
    /** After `onRoute`: jump to `#hash` when it resolves, else to the top. */
    afterNavigate(hash) {
      if (enabled && !scrollToHash(doc, hash)) scrollTo(0, 0);
    },
    /** Back/Forward: save the entry we are leaving, then restore the one we landed on. */
    onPop(state) {
      save(cur);
      const i = idxOf(state);
      if (i === null) { // entry made outside the router (e.g. a native `#frag` link): tag it
        seq += 1;
        cur = seq;
        if (enabled) hist.replaceState(token(state, cur), "", here());
      } else {
        cur = i;
        seq = Math.max(seq, i);
      }
    },
    /** After `onRoute` on Back/Forward: saved `{ x, y }`, else the `#hash` anchor, else the top. */
    restore() {
      if (!enabled) return;
      const pos = saved.get(cur);
      if (pos !== undefined) scrollTo(pos.x, pos.y);
      else if (!scrollToHash(doc, win.location.hash)) scrollTo(0, 0);
    },
    destroy() {
      if (enabled && typeof prevMode === "string") hist.scrollRestoration = prevMode;
    },
  };
}
