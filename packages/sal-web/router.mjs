// SPA router for sal-web: intercepts same-origin `<a href>` clicks and drives
// the History API. Zero dependencies, strict ES2022.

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
 * - `onRoute(pathWithQuery)` runs after every navigation and `popstate`.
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
  const scrollAfter = (u) => {
    if (!scrollToTop) return;
    if (u.hash.length > 1) {
      let id = u.hash.slice(1);
      try { id = decodeURIComponent(id); } catch { /* keep raw */ }
      const target = typeof doc.getElementById === "function" ? doc.getElementById(id) : null;
      if (target !== null && typeof target.scrollIntoView === "function") {
        target.scrollIntoView();
        return;
      }
    }
    if (typeof win.scrollTo === "function") win.scrollTo(0, 0);
  };

  function navigate(path, { replace = false } = {}) {
    if (destroyed) return false;
    const u = resolve(path);
    if (u === null) return false;
    const next = u.pathname + u.search + u.hash;
    if (next === currentPath() + loc().hash) return false; // already there: no history entry, no onRoute
    win.history[replace ? "replaceState" : "pushState"]({ sal: 1 }, "", next);
    scrollAfter(u);
    notify();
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
  const onPop = () => notify();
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
  }

  return { navigate, currentPath, destroy };
}
