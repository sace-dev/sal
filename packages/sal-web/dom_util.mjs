// Shared helpers for the sal-web DOM patcher (element metadata + attribute diffing).
import { headingLevel, isSafeUrl, normalizeKind } from "./dom_style.mjs";

// Element -> { node, k, tag, island, chunk } for every element the patcher owns.
export const META = new WeakMap();

export function tagFor(node, parentK) {
  switch (normalizeKind(node.k)) {
    case "text": return parentK === "row" || parentK === "button" || parentK === "link" ? "span" : "p";
    case "heading": return `h${headingLevel(node)}`;
    case "button": return "button";
    case "input": return "input";
    case "toggle": return "label";
    case "link": return "a";
    case "code": return "pre";
    case "badge": return "span";
    case "image": return "img";
    case "textarea": case "select": case "option": case "dialog": return normalizeKind(node.k);
    case "divider": return "hr";
    default: return "div";
  }
}

export const isNode = (n) => n !== null && typeof n === "object";
export const kids = (node) => (Array.isArray(node?.c) ? node.c.filter(isNode) : []);
export const strOrNull = (v) => (typeof v === "string" || typeof v === "number" ? String(v) : null);
export const textOf = (node) => strOrNull(node.text) ?? "";
export const nonEmpty = (v) => (typeof v === "string" && v !== "" ? v : null);
export const safeOrNull = (v) => (isSafeUrl(v) ? v : null);

export function keyOf(node) {
  const key = strOrNull(node?.key);
  return key === "" ? null : key;
}

export function setAttr(el, name, value) {
  if (value === null) {
    if (el.hasAttribute(name)) el.removeAttribute(name);
  } else if (el.getAttribute(name) !== value) {
    el.setAttribute(name, value);
  }
}

export function setProp(el, name, value) {
  if (el[name] !== value) el[name] = value;
}

export function setText(el, text) {
  if (el.textContent !== text) el.textContent = text;
}
