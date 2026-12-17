// `mountSalApp`: drives a SAL WASM app over the sal-ui/v1 wire contract. SAL exports
// `salAppInit(path)` and `salAppEvent(eventJson)` or pure-functional `salAppEvent(state, eventJson)`
// (bare or `<ns>::salApp*`), returning `SalFrame` JSON whose optional `state` is threaded back in.

import { asRegistry, baseHref, chunkLoaderFor, loadSal, locationPath, resolveSalApp } from "./app_boot.mjs";
import { createEventLoop, parseFrame } from "./app_loop.mjs";
import { createCommandRunner, runFrameCmds } from "./cmds.mjs";

export { normalizeEvent, parseFrame } from "./app_loop.mjs";

/**
 * Options: `root` (gets class `sal-root`), `sal` | `wasmUrl` (+ `bridgeUrl`, default `<wasmUrl>.mjs`;
 * both relative to the page), `initialPath`, `islands` (registry or handler map), `router` (existing
 * `{ navigate, currentPath?, destroy? }`, else `createSpaRouter`), `chunks` (loader or
 * `{ name: { wasm, bridge } }` map), `manifestUrl`, `cmdOptions`, `win`, `doc`, plus seams `dom`,
 * `createRouter`, `fetchImpl`, `importImpl`, `onPrefetch`, `onError`. A WASM trap stops the app.
 * Returns `{ dispatch, navigate, destroy, islands, chunks, sal, tree, trapped, appState }`.
 */
export async function mountSalApp(options = {}) {
  const win = options.win ?? globalThis.window;
  const doc = options.doc ?? globalThis.document;
  const root = typeof options.root === "string" ? doc?.querySelector(options.root) : options.root;
  if (!root) throw new Error("mountSalApp requires a root element or selector");
  if (typeof root.classList?.add === "function") root.classList.add("sal-root");
  const base = baseHref(doc, win);
  const onError = options.onError ?? ((err) => globalThis.console?.error?.("[sal-web]", err));
  const fetchImpl = options.fetchImpl ?? win?.fetch?.bind(win) ?? globalThis.fetch;
  const importImpl = options.importImpl ?? ((href) => import(href));
  const rawSal = options.sal ?? await loadSal({ ...options, fetchImpl, importImpl, base });
  const sal = resolveSalApp(rawSal);
  const dom = options.dom ?? await import("./dom.mjs");
  const chunks = chunkLoaderFor(options, fetchImpl, importImpl, base);
  const islands = asRegistry(options.islands, chunks, onError);
  let prevTree = null, destroyed = false, router = null;

  const ctx = {
    dispatch: (ev) => loop.dispatch(ev),
    onIslandMount: (el, n) => { islands.mount(el, { island: n.island, chunk: n.chunk, id: n.id, value: n.value }); },
    onIslandUpdate: (el, n) => { islands.update?.(el, n); },
    onIslandUnmount: (el) => { islands.unmount(el); },
  };
  const runner = createCommandRunner({
    win, doc, root, fetchImpl, chunkLoader: chunks,
    router: { navigate: (path, opts) => navigate(path, opts) },
    dispatch: (ev) => loop.dispatch(ev), isLive: () => !destroyed,
    ...options.cmdOptions,
  });

  function applyFrame(raw) {
    if (destroyed) return;
    const frame = parseFrame(raw);
    if (!frame) return;
    if (typeof frame.state === "string") loop.setState(frame.state);
    if (typeof frame.title === "string" && frame.title !== "" && doc) doc.title = frame.title.slice(0, 512);
    dom.patchTree(root, prevTree, frame.tree, ctx);
    prevTree = frame.tree;
    runFrameCmds(frame.cmds ?? [], { runner, dispatch: (ev) => loop.dispatch(ev), isLive: () => !destroyed, onError });
  }
  const loop = createEventLoop({ sal, applyFrame, onError, setTimeoutImpl: win?.setTimeout?.bind(win) });

  if (options.router && typeof options.router.navigate === "function") router = options.router;
  else {
    const createRouter = options.createRouter ?? (await import("./router.mjs")).createSpaRouter;
    router = createRouter({ win, doc, onRoute: (path) => loop.dispatch({ kind: "route", id: "", value: path }), onPrefetch: options.onPrefetch });
  }
  const ownsRouter = router !== options.router;
  const detachEvents = dom.attachDelegatedEvents(root, loop.dispatch);

  function navigate(path, opts = {}) {
    if (!destroyed) router.navigate(path, { replace: opts.replace === true });
  }

  loop.init(options.initialPath ?? router.currentPath?.() ?? locationPath(win));

  function destroy() {
    if (destroyed) return;
    destroyed = true;
    loop.stop();
    runner.dispose();
    if (typeof detachEvents === "function") detachEvents();
    if (ownsRouter) router.destroy?.();
    islands.unmountAll?.();
  }

  return {
    dispatch: loop.dispatch, navigate, destroy, islands, chunks, sal,
    get tree() { return prevTree; }, get trapped() { return loop.trapped; }, get appState() { return loop.appState; },
  };
}
