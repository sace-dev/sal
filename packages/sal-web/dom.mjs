// Generic `sal-ui/v1` browser DOM patcher: UiNode JSON -> semantic HTML.
// Zero dependencies, strict ES2022. Never parses HTML strings: every piece of
// text goes through `textContent`, every class through an allowlist, and every
// URL through `isSafeUrl`.
import { CONTAINERS, normalizeKind } from "./dom_style.mjs";
import { META, isNode, keyOf, kids, strOrNull, tagFor } from "./dom_util.mjs";
import { createEl, textOnly, updateEl } from "./dom_build.mjs";
import { afterChildren, syncDialog } from "./dom_forms.mjs";
import { isConfigChunk } from "./islands_builtin.mjs";

export { UI_KINDS, computeClassName, headingLevel, isSafeUrl, normalizeKind } from "./dom_style.mjs";
export { attachDelegatedEvents } from "./dom_events.mjs";

/** Fire `onIslandUnmount` for every island in a subtree that is about to go away. */
function unmountTree(el, st) {
  const meta = META.get(el);
  if (meta === undefined) return;
  if (meta.k === "island") {
    if (typeof st.ctx.onIslandUnmount === "function") st.ctx.onIslandUnmount(el, meta.node);
    return; // island internals belong to the host
  }
  if (CONTAINERS.has(meta.k)) for (const child of Array.from(el.childNodes)) unmountTree(child, st);
}

function removeEl(parentEl, el, st) {
  unmountTree(el, st);
  parentEl.removeChild(el);
}

function patchNode(el, next, st, parentK) {
  const k = normalizeKind(next.k);
  const tag = tagFor(next, parentK);
  const meta = META.get(el);
  const sameIsland = k !== "island" || (meta?.island === strOrNull(next.island) && // JSON config chunk = props
    (meta?.chunk === strOrNull(next.chunk) || (isConfigChunk(meta?.chunk) && isConfigChunk(next.chunk))));
  if (meta === undefined || meta.k !== k || meta.tag !== tag || !sameIsland) {
    const fresh = createEl(next, st, parentK);
    unmountTree(el, st);
    el.parentNode.replaceChild(fresh, el);
    return fresh;
  }
  if (textOnly(k, next)) for (const c of Array.from(el.childNodes)) if (META.has(c)) removeEl(el, c, st); // back to text
  updateEl(el, next, k, tag);
  if (k === "island") st.updates.push([el, next]);
  if (CONTAINERS.has(k) && !textOnly(k, next)) patchChildren(el, kids(next), st, k); // keep the label text
  afterChildren(el, next, k, st);
  return el;
}

/** Keyed child reconciliation: `key` matches across positions, unkeyed match in order. */
function patchChildren(parentEl, nextC, st, parentK) {
  const keyed = new Map();
  const loose = [];
  for (const el of Array.from(parentEl.childNodes)) {
    const meta = META.get(el);
    const key = meta === undefined ? null : keyOf(meta.node);
    if (meta === undefined) parentEl.removeChild(el);
    else if (key === null) loose.push(el);
    else if (keyed.has(key)) removeEl(parentEl, el, st);
    else keyed.set(key, el);
  }
  const matches = nextC.map((node) => {
    const key = keyOf(node);
    if (key === null) return loose.shift() ?? null;
    const el = keyed.get(key) ?? null;
    keyed.delete(key);
    return el;
  });
  for (const el of [...keyed.values(), ...loose]) removeEl(parentEl, el, st);
  nextC.forEach((node, i) => {
    const el = matches[i] === null ? createEl(node, st, parentK) : patchNode(matches[i], node, st, parentK);
    const ref = parentEl.childNodes[i] ?? null;
    if (el !== ref) parentEl.insertBefore(el, ref);
  });
}

/**
 * Render `nextNode` into `container`, owning exactly one child element and reusing DOM from the
 * previous render. Every non-owned child (whitespace, a `<p>Loading…</p>` placeholder, ...) is
 * removed first so app trees never pile up. `prevNode` is accepted for API symmetry; the patcher
 * diffs against what it last rendered into the DOM. `ctx.onIslandMount(el, node)` /
 * `ctx.onIslandUpdate(el, node)` (kept island, same `island`/`chunk`) fire after the patch and
 * `ctx.onIslandUnmount(el, prevNode)` before removal. Returns the root element (or null).
 */
export function patchTree(container, prevNode, nextNode, ctx = {}) {
  const st = { doc: container.ownerDocument ?? ctx.doc ?? globalThis.document, ctx, mounts: [], updates: [], dialogs: [] };
  let cur = null;
  for (const child of Array.from(container.childNodes)) {
    if (cur === null && META.has(child)) cur = child;
    else removeEl(container, child, st);
  }
  let root = null;
  if (!isNode(nextNode)) {
    if (cur !== null) removeEl(container, cur, st);
  } else if (cur !== null) {
    root = patchNode(cur, nextNode, st, null);
  } else {
    root = container.appendChild(createEl(nextNode, st, null));
  }
  for (const [el, node] of st.dialogs) if (el.parentNode != null) syncDialog(el, node); // connected now
  if (typeof ctx.onIslandUpdate === "function") for (const [el, node] of st.updates) ctx.onIslandUpdate(el, node);
  if (typeof ctx.onIslandMount === "function") for (const [el, node] of st.mounts) ctx.onIslandMount(el, node);
  return root;
}

/** The UiNode last rendered into an element owned by the patcher, if any. */
export function nodeOf(el) {
  return META.get(el)?.node;
}
