// Post-children sync for sal-web form controls: `<select>` value and `<dialog>` open state.
import { strOrNull } from "./dom_util.mjs";

/** Post-children sync: `<select>` picks its value only once its `<option>`s exist. */
export function afterChildren(el, node, k, st) {
  if (k === "select") {
    const v = strOrNull(node.value) ?? "";
    if (el.value !== v) el.value = v;
  } else if (k === "dialog") {
    st.dialogs.push([el, node]);
  }
}

/** Open / close a `<dialog>` to match `node.open === true` (modal when `showModal` works). */
export function syncDialog(el, node) {
  const want = node.open === true;
  const isOpen = el.open === true || el.hasAttribute("open");
  if (want === isOpen) return;
  if (want) {
    try {
      if (typeof el.showModal !== "function") throw new TypeError("no showModal");
      el.showModal();
    } catch {
      el.setAttribute("open", ""); // disconnected / legacy: non-modal fallback
    }
  } else if (typeof el.close === "function") {
    el.close();
  } else {
    el.removeAttribute("open");
  }
}
