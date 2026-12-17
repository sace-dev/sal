// Delegated DOM events for the sal-web patcher -> `SalEvent` objects.
import { isSafeUrl } from "./dom_style.mjs";
import { META, strOrNull } from "./dom_util.mjs";

const CLICKABLE = new Set(["button", "link"]);

/** Nearest owned element (of `kinds`, when given) from `target` up to `container`. */
function findOwned(target, container, kinds = null) {
  for (let n = target; n != null && n !== container; n = n.parentNode) {
    const meta = META.get(n);
    if (meta !== undefined && (kinds === null || kinds.has(meta.k))) return [n, meta];
  }
  return null;
}

/**
 * One delegated listener per event type on `container`. Emits `SalEvent`s
 * `{ kind, id, value, checked, ok: true, status: 0 }` for nodes with an `id`:
 * `click` (button, link), `input` (input, textarea, select change), `toggle` (checkbox
 * change), `submit` (form submit or Enter in an input), `close` (dialog Esc `cancel`, which is
 * `preventDefault`ed so SAL owns `open`, or a `close` while SAL still says `open: true`). `opts.onPrefetch(href)` fires once per
 * safe link href on `pointerenter`/`focusin`. Returns a detach function.
 */
export function attachDelegatedEvents(container, dispatchEvent, opts = {}) {
  const emit = (kind, meta, value = "", checked = false) => {
    const id = strOrNull(meta.node.id);
    if (id === null || id === "") return;
    dispatchEvent({ kind, id, value, checked, ok: true, status: 0 });
  };
  const onEvent = (e) => {
    const hit = findOwned(e.target, container, e.type === "click" ? CLICKABLE : null); // icon in a button
    if (hit === null) return;
    const [el, meta] = hit;
    if (e.type === "click") {
      if (meta.k === "button" && meta.node.disabled !== true) emit("click", meta);
      else if (meta.k === "link") emit("click", meta, el.getAttribute("href") ?? "");
    } else if (e.type === "input" && (meta.k === "input" || meta.k === "textarea")) {
      emit("input", meta, String(el.value ?? ""));
    } else if (e.type === "change" && meta.k === "select") {
      emit("input", meta, String(el.value ?? ""));
    } else if (e.type === "change" && meta.k === "toggle") {
      emit("toggle", meta, "", el.firstChild.checked === true);
    } else if (e.type === "keydown" && meta.k === "input" && e.key === "Enter" && e.isComposing !== true) {
      emit("submit", meta, String(el.value ?? ""));
    } else if (e.type === "submit") {
      e.preventDefault();
      emit("submit", meta);
    }
  };
  // `cancel` / `close` do not bubble: capture them on the container, only from the dialog itself.
  const onDialog = (e) => {
    const meta = META.get(e.target);
    if (meta?.k !== "dialog") return;
    if (e.type === "cancel") e.preventDefault();
    else if (meta.node.open !== true) return; // SAL closed it: nothing to report
    if (meta.closeSent === true) return; // one `close` per rendered frame (cancel + close)
    meta.closeSent = true;
    queueMicrotask(() => { meta.closeSent = false; }); // re-arm if SAL answers without re-rendering
    emit("close", meta);
  };
  const seen = new Set();
  const onHover = (e) => {
    const hit = findOwned(e.target, container);
    if (hit === null || hit[1].k !== "link") return;
    const href = hit[0].getAttribute("href");
    if (!isSafeUrl(href) || seen.has(href)) return;
    seen.add(href);
    opts.onPrefetch(href);
  };
  const types = ["click", "input", "change", "keydown", "submit"];
  for (const t of types) container.addEventListener(t, onEvent);
  for (const t of ["cancel", "close"]) container.addEventListener(t, onDialog, true);
  const prefetch = typeof opts.onPrefetch === "function";
  if (prefetch) {
    container.addEventListener("pointerenter", onHover, true);
    container.addEventListener("focusin", onHover);
  }
  return () => {
    for (const t of types) container.removeEventListener(t, onEvent);
    for (const t of ["cancel", "close"]) container.removeEventListener(t, onDialog, true);
    if (prefetch) {
      container.removeEventListener("pointerenter", onHover, true);
      container.removeEventListener("focusin", onHover);
    }
  };
}
