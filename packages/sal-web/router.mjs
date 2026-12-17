// SPA router for sal-web: intercepts same-origin `<a href>` clicks and drives
// the History API, with per-entry scroll restoration (`router_scroll.mjs`). Zero deps, ES2022.
import { createScrollMemory } from "./router_scroll.mjs";

export { scrollToHash } from "./router_scroll.mjs";

function findAnchor(target) {
  for (let n = target; n != null; n = n.parentNode) {
    if (n.tagName === "A" && typeof n.getAttribute === "function" && n.getAttribute("href") !== null) return n;
  }
  return null;
}

function isModified(e) {
  return e.defaultPrevented === true || (e.button ?? 0) !== 0 ||
    e.metaKey === true || e.ctrlKey === true || e.shiftKey === true || e.altKey === true;
}

function opensElsewhere(a) {
  const target = a.getAttribute("target");
  if (target !== null && target !== "" && target !== "_self") return true;
  if (a.hasAttribute("download")) return true;
  if (/(^|\s)external(\s|$)/i.test(a.getAttribute("rel") ?? "")) return true;
  return a.getAttribute("data-sal-reload") !== null;
}

/**
 * createSpaRouter({ win, doc, onRoute, onPrefetch, scrollToTop })
 * - `onRoute(pathWithQuery)` runs after every navigation and `popstate`; then (unless
 *   `scrollToTop: false`) a push/replace scrolls to the `#hash` element or the top, and
 *   Back/Forward restores that entry's saved scroll position (up to 64 entries).
 * - `onPrefetch(pathWithQuery)` runs once per internal link on hover/focus.
 * - Modified clicks, `target` != `_self`, `download`, `rel="external"`, `data-sal-reload`,
 *   other origins and same-page `#hash` links are left to the browser.
 * Returns `{ navigate(path, { replace }), currentPath(), destroy() }`; `navigate` to the current
 * `pathname + search + hash` is a no-op that returns `false`.
 */
export function createSpaRouter({ win = globalThis.window, doc = win?.document, onRoute, onPrefetch, scrollToTop = true } = {}) {
  if (win == null || doc == null) throw new TypeError("createSpaRouter requires win and doc");
  const loc = () => win.location;
  let destroyed = false;
  const resolve = (href) => {
    if (typeof href !== "string") return null;
    try {
      const u = new URL(href, loc().href);
      if (u.protocol !== "http:" && u.protocol !== "https:") return null;
      return u.origin === loc().origin ? u : null;
    } catch {
      return null;
    }
  };

  const currentPath = () => loc().pathname + loc().search;
  const notify = () => {
    if (typeof onRoute === "function") onRoute(currentPath());
  };
  const scroll = createScrollMemory(win, doc, scrollToTop !== false);

  function navigate(path, { replace = false } = {}) {
    if (destroyed) return false;
    const u = resolve(path);
    if (u === null) return false;
    const next = u.pathname + u.search + u.hash;
    if (next === currentPath() + loc().hash) return false; // already there: no history entry, no onRoute
    if (replace) scroll.replaceState(next);
    else scroll.pushState(next);
    notify();
    scroll.afterNavigate(u.hash);
    return true;
  }

  const onClick = (e) => {
    if (isModified(e)) return;
    const a = findAnchor(e.target);
    if (a === null || opensElsewhere(a)) return;
    const u = resolve(a.getAttribute("href"));
    if (u === null) return;
    if (u.hash !== "" && u.pathname === loc().pathname && u.search === loc().search) return;
    e.preventDefault();
    navigate(u.href);
  };
  const onPop = (e) => {
    scroll.onPop(e?.state ?? win.history.state);
    notify();
    scroll.restore();
  };
  const seen = new Set();
  const onHover = (e) => {
    if (typeof onPrefetch !== "function") return;
    const a = findAnchor(e.target);
    if (a === null || opensElsewhere(a)) return;
    const u = resolve(a.getAttribute("href"));
    if (u === null) return;
    const key = u.pathname + u.search;
    if (key === currentPath() || seen.has(key)) return;
    seen.add(key);
    onPrefetch(key);
  };

  const wire = [[doc, "click", onClick, false], [doc, "pointerenter", onHover, true], [doc, "focusin", onHover, false], [win, "popstate", onPop, false]];
  for (const [t, type, fn, cap] of wire) t.addEventListener(type, fn, cap);
  function destroy() {
    if (destroyed) return;
    destroyed = true;
    for (const [t, type, fn, cap] of wire) t.removeEventListener(type, fn, cap);
    scroll.destroy();
  }

  return { navigate, currentPath, destroy };
}
