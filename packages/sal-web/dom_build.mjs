// Element creation and in-place attribute/text updates for the sal-web DOM patcher.
// Text only ever goes through `textContent`; URLs only through `isSafeUrl`.
import { CONTAINERS, computeClassName, normalizeKind } from "./dom_style.mjs";
import { afterChildren } from "./dom_forms.mjs";
import { META, keyOf, kids, nonEmpty, safeOrNull, setAttr, setProp, setText, strOrNull, tagFor, textOf } from "./dom_util.mjs";

/** A `button` / `link` with no children renders its `text`; with children, the children are its label. */
export const textOnly = (k, node) => (k === "button" || k === "link") && kids(node).length === 0;

export function updateEl(el, node, k, tag) {
  META.set(el, { node, k, tag, island: strOrNull(node.island), chunk: strOrNull(node.chunk) });
  const cls = computeClassName(node);
  if (el.className !== cls) el.className = cls;
  setAttr(el, "data-sal-id", strOrNull(node.id));
  setAttr(el, "data-sal-key", keyOf(node));
  let label = nonEmpty(node.aria); // `aria` on any node -> `aria-label`
  switch (k) {
    case "text": case "heading": case "badge":
      setText(el, textOf(node));
      break;
    case "button":
      if (textOnly(k, node)) setText(el, textOf(node));
      setProp(el, "disabled", node.disabled === true);
      break;
    case "link": {
      const href = safeOrNull(node.href);
      if (textOnly(k, node)) setText(el, textOf(node));
      setAttr(el, "href", href);
      setAttr(el, "rel", href !== null && /^https?:/i.test(href) ? "noopener noreferrer" : null);
      break;
    }
    case "code":
      setText(el.firstChild, textOf(node));
      break;
    case "toggle":
      setProp(el.firstChild, "checked", node.checked === true);
      setProp(el.firstChild, "disabled", node.disabled === true);
      setText(el.lastChild, textOf(node));
      break;
    case "input": case "textarea": {
      // Only write when different: keeps focus, caret and selection intact.
      const v = strOrNull(node.value) ?? "";
      if (el.value !== v) el.value = v;
      setAttr(el, "placeholder", strOrNull(node.placeholder));
      label ??= strOrNull(node.placeholder);
      setProp(el, "disabled", node.disabled === true);
      break;
    }
    case "select":
      setProp(el, "disabled", node.disabled === true); // value is synced after the options (`afterChildren`)
      break;
    case "option":
      setProp(el, "value", strOrNull(node.value) ?? "");
      setText(el, strOrNull(node.text) ?? "");
      setProp(el, "disabled", Boolean(node.disabled));
      break;
    case "dialog":
      label ??= nonEmpty(textOf(node)); // `open` is synced once the dialog is connected (`syncDialog`)
      break;
    case "image":
      setAttr(el, "src", safeOrNull(node.src));
      setAttr(el, "alt", strOrNull(node.alt) ?? "");
      break;
    case "island":
      setAttr(el, "data-sal-island", strOrNull(node.island));
      setAttr(el, "data-sal-chunk", strOrNull(node.chunk));
      break;
    default:
      break;
  }
  setAttr(el, "aria-label", label);
}

export function createEl(node, st, parentK) {
  const k = normalizeKind(node.k);
  const tag = tagFor(node, parentK);
  const el = st.doc.createElement(tag);
  if (k === "button") el.setAttribute("type", "button");
  else if (k === "input") el.setAttribute("type", "text");
  else if (k === "toggle") {
    const box = st.doc.createElement("input");
    box.setAttribute("type", "checkbox");
    el.appendChild(box);
    el.appendChild(st.doc.createElement("span"));
  } else if (k === "code") el.appendChild(st.doc.createElement("code"));
  else if (k === "image") {
    el.setAttribute("loading", "lazy");
    el.setAttribute("decoding", "async");
  } else if (k === "spacer") el.setAttribute("aria-hidden", "true");
  updateEl(el, node, k, tag);
  if (CONTAINERS.has(k)) for (const child of kids(node)) el.appendChild(createEl(child, st, k));
  afterChildren(el, node, k, st);
  if (k === "island") st.mounts.push([el, node]);
  return el;
}
