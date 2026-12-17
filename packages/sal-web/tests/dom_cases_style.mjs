// Golden parity: every style token `packages/sal-ui/style.sal` emits -> an allowlisted `sal-*`
// class that the Apollo CSS defines; plus `apollo*.css` comment / `@import` syntax checks.
import assert from "node:assert/strict";
import { readFileSync, readdirSync } from "node:fs";
import { computeClassName } from "../dom.mjs";

export const cases = [];
const test = (name, fn) => cases.push([name, fn]);

const WEB = new URL("../", import.meta.url);
const read = (rel, base = WEB) => readFileSync(new URL(rel, base), "utf8");
const CSS_FILES = readdirSync(WEB).filter((f) => /^apollo.*\.css$/.test(f)).sort();
const stripComments = (css) => css.replace(/\/\*[\s\S]*?\*\//g, "");

// `function <fn>(...) returns String do return match ... end end` -> every non-empty literal.
function emittedTokens(src, fn) {
  const start = src.indexOf(`function ${fn}(`);
  assert.ok(start >= 0, `sal-ui/style.sal lost ${fn}`);
  const body = src.slice(start, src.indexOf("\n  end\n", start));
  return [...body.matchAll(/^\s*"([^"]*)"\s*$/gm)].map((m) => m[1]).filter((t) => t !== "");
}

const WIRE = [
  ["tone", "toneName"], ["surface", "surfaceName"], ["pad", "spaceName"], ["gap", "spaceName"],
  ["radius", "radiusName"], ["align", "alignName"], ["justify", "justifyName"],
  ["size", "textSizeName"], ["weight", "fontWeightName"], ["maxW", "maxWidthName"],
];

test("golden: every sal-ui/style.sal token maps to a defined sal-* class", () => {
  const style = read("../sal-ui/style.sal");
  const css = stripComments(CSS_FILES.map((f) => read(f)).join("\n"));
  const defined = (cls) => new RegExp(`\\.${cls.replace(/[-]/g, "\\-")}(?![\\w-])`).test(css);
  const samples = [];
  for (const [key, fn] of WIRE) {
    const tokens = emittedTokens(style, fn);
    assert.ok(tokens.length >= 4, `${fn}: parsed ${tokens}`);
    for (const t of tokens) samples.push([key, t]);
  }
  for (let n = 1; n <= 12; n += 1) samples.push(["cols", n]);
  for (const flag of ["grow", "wrap", "mono"]) samples.push([flag, true]);
  for (const w of [400, 500, 600, 700, "400", "500", "600", "700"]) samples.push(["weight", w]);
  samples.push(["tone", "warning"]);
  const dropped = [], undefinedCss = [];
  for (const [key, v] of samples) {
    const classes = computeClassName({ k: "box", s: { [key]: v } }).split(" ").slice(1);
    if (classes.length !== 1) { dropped.push(`${key}=${v}`); continue; }
    if (!defined(classes[0])) undefinedCss.push(classes[0]);
  }
  assert.deepEqual(dropped, [], "tokens dropped by dom_style.mjs");
  assert.deepEqual(undefinedCss, [], "classes missing from apollo*.css");
  assert.ok(samples.length > 60, `only ${samples.length} samples`);
});

test("golden: the sal-ui codec fixtures render their full class lists", () => {
  const cls = (s) => computeClassName({ k: "button", s });
  assert.equal(cls({ tone: "accent", surface: "elevated", pad: "sm", radius: "md", weight: "semibold" }),
    "sal-btn sal-tone-accent sal-surface-elevated sal-pad-2 sal-radius-md sal-weight-semibold");
  assert.equal(cls({ tone: "default", surface: "code", pad: "md", radius: "md", size: "sm", mono: true }),
    "sal-btn sal-tone-default sal-surface-code sal-pad-3 sal-radius-md sal-size-sm sal-mono");
  assert.equal(cls({ surface: "pill", pad: "xs", radius: "full", size: "3xl", weight: "medium", maxW: "none" }),
    "sal-btn sal-surface-pill sal-pad-1 sal-radius-full sal-size-3xl sal-weight-medium sal-maxw-none");
  assert.equal(cls({ surface: "none", pad: "none", gap: "xl", size: "2xl" }), "sal-btn sal-surface-none sal-pad-0 sal-gap-5 sal-size-2xl");
});

test("apollo*.css: balanced comments, valid @imports first, every import exists", () => {
  assert.ok(CSS_FILES.includes("apollo.css") && CSS_FILES.length >= 5, CSS_FILES.join());
  for (const f of CSS_FILES) {
    const css = read(f);
    let depth = 0;
    for (const m of css.matchAll(/\/\*|\*\//g)) {
      depth += m[0] === "/*" ? 1 : -1;
      assert.ok(depth === 0 || depth === 1, `${f}: nested or stray comment marker at ${m.index}`);
    }
    assert.equal(depth, 0, `${f}: unterminated comment`);
    const body = stripComments(css);
    let braces = 0;
    for (const ch of body) { braces += ch === "{" ? 1 : ch === "}" ? -1 : 0; assert.ok(braces >= 0, `${f}: stray }`); }
    assert.equal(braces, 0, `${f}: unbalanced braces`);
  }
  const entry = stripComments(read("apollo.css")).trim().split("\n").map((l) => l.trim()).filter(Boolean);
  assert.ok(entry.length >= 4);
  for (const line of entry) {
    const m = /^@import url\("\.\/(apollo_[a-z]+\.css)"\);$/.exec(line);
    assert.ok(m, `apollo.css: only @import url("./apollo_*.css"); allowed, got ${JSON.stringify(line)}`);
    assert.ok(CSS_FILES.includes(m[1]), `apollo.css imports missing ${m[1]}`);
  }
  const imported = new Set(entry.map((l) => /apollo_[a-z]+\.css/.exec(l)[0]));
  assert.deepEqual(CSS_FILES.filter((f) => f !== "apollo.css" && !imported.has(f)), [], "every layer is imported");
});
