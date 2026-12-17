// sal-ui/v1 style tokens, kinds and URL safety for the sal-web DOM patcher.
// Every class comes from an allowlist; every URL passes `isSafeUrl`.

// Mirrors `sal-ui/types.sal::acceptsChildren` (button / link hold children, e.g. icon + label).
export const CONTAINERS = new Set(["row", "col", "stack", "scroll", "grid", "box", "button", "link", "select", "dialog"]);

const BASE_CLASS = Object.freeze({
  row: "sal-row", col: "sal-col", stack: "sal-stack", scroll: "sal-scroll",
  grid: "sal-grid", box: "sal-box", text: "sal-text", heading: "sal-heading",
  button: "sal-btn", input: "sal-input", toggle: "sal-toggle", link: "sal-link",
  code: "sal-code", badge: "sal-badge", image: "sal-img", island: "sal-island",
  spacer: "sal-spacer", textarea: "sal-textarea", select: "sal-select", option: "sal-option",
  dialog: "sal-dialog", divider: "sal-divider",
});

/** Every `UiNode.k` value understood by the patcher. */
export const UI_KINDS = Object.freeze(Object.keys(BASE_CLASS));

// Spacing scale -> `sal-pad-N` / `sal-gap-N` (0..6). `xxl` / `2xl` kept for older emitters.
const SCALE = Object.freeze({ none: 0, xs: 1, sm: 2, md: 3, lg: 4, xl: 5, xxl: 6, "2xl": 6 });
const WEIGHT_NUM = Object.freeze({ 400: "normal", 500: "medium", 600: "semibold", 700: "bold" });

// Superset of every token string `packages/sal-ui/style.sal` emits (golden-tested against it).
const ENUM_TOKENS = Object.freeze({
  tone: ["default", "muted", "accent", "teal", "ochre", "success", "warning", "danger"],
  surface: ["none", "card", "elevated", "glass", "code", "pill"],
  radius: ["none", "sm", "md", "lg", "full"],
  align: ["start", "center", "end", "stretch", "baseline"],
  justify: ["start", "center", "end", "between", "around", "evenly"],
  size: ["xs", "sm", "md", "lg", "xl", "2xl", "3xl"],
  weight: ["normal", "medium", "semibold", "bold"],
  maxW: ["none", "sm", "md", "lg", "xl", "full"],
});

const TOKEN_ORDER = Object.freeze([
  "tone", "surface", "pad", "gap", "radius", "align", "justify",
  "size", "weight", "cols", "grow", "wrap", "mono", "maxW",
]);

const UNSAFE_URL_CHARS = /[\u0000-\u0020\u007f-\u009f\u2028\u2029\\]/;

/**
 * True only for relative paths (`/x`, `./x`, `../x`, `#x`, `?x`) and absolute
 * `http:`/`https:` URLs. Rejects `javascript:`, `data:`, `vbscript:`, any other
 * scheme, protocol-relative `//host`, backslashes, whitespace and control chars.
 */
export function isSafeUrl(url) {
  if (typeof url !== "string" || url.length === 0 || url.length > 4096) return false;
  if (UNSAFE_URL_CHARS.test(url) || url.startsWith("//")) return false;
  const c = url[0];
  if (c === "/" || c === "#" || c === "?") return true;
  if (url.startsWith("./") || url.startsWith("../")) return true;
  return /^https?:\/\/[^/?#@]/i.test(url); // non-empty host (parity with sal-ui `isSafeHref`)
}

/** Unknown or missing kinds render as a plain `box`. */
export function normalizeKind(k) {
  return typeof k === "string" && Object.hasOwn(BASE_CLASS, k) ? k : "box";
}

export function headingLevel(node) {
  const n = Number(node?.level);
  if (!Number.isFinite(n)) return 2;
  return Math.min(4, Math.max(1, Math.trunc(n)));
}

function scaleToken(v) {
  if (Number.isInteger(v) && v >= 0 && v <= 6) return v;
  return typeof v === "string" && Object.hasOwn(SCALE, v) ? SCALE[v] : null;
}

function tokenClass(name, v) {
  switch (name) {
    case "pad":
    case "gap": {
      const n = scaleToken(v);
      return n === null ? null : `sal-${name}-${n}`;
    }
    case "cols":
      return Number.isInteger(v) && v >= 1 && v <= 12 ? `sal-cols-${v}` : null;
    case "grow":
    case "wrap":
    case "mono":
      return v === true ? `sal-${name}` : null;
    case "weight":
      if ((typeof v === "number" || typeof v === "string") && Object.hasOwn(WEIGHT_NUM, v)) return `sal-weight-${WEIGHT_NUM[v]}`;
      break;
    default:
      break;
  }
  const allowed = ENUM_TOKENS[name];
  if (!allowed || typeof v !== "string" || !allowed.includes(v)) return null;
  return `sal-${name === "maxW" ? "maxw" : name}-${v}`;
}

/** Deterministic, allowlisted `sal-*` class string for a UiNode. */
export function computeClassName(node) {
  const k = normalizeKind(node?.k);
  const out = [BASE_CLASS[k]];
  if (k === "heading") out.push(`sal-h${headingLevel(node)}`);
  const s = node?.s;
  if (s !== null && typeof s === "object") {
    for (const name of TOKEN_ORDER) {
      if (!Object.hasOwn(s, name)) continue;
      const cls = tokenClass(name, s[name]);
      if (cls !== null) out.push(cls);
    }
  }
  return out.join(" ");
}
