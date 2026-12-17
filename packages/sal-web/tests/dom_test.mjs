// Test runner for packages/sal-web/{dom,router}.mjs (zero npm deps).
// Run: node packages/sal-web/tests/dom_test.mjs
import { cases as render } from "./dom_cases_render.mjs";
import { cases as safety } from "./dom_cases_safety.mjs";
import { cases as events } from "./dom_cases_events.mjs";
import { cases as style } from "./dom_cases_style.mjs";
import { cases as audit } from "./dom_cases_audit.mjs";
import { cases as forms } from "./dom_cases_forms.mjs";
import { cases as dialog } from "./dom_cases_dialog.mjs";
import { cases as scroll } from "./dom_cases_scroll.mjs";
import { cases as scroll2 } from "./dom_cases_scroll2.mjs";
import { cases as low } from "./dom_cases_low.mjs";

const tests = [...render, ...safety, ...events, ...style, ...audit, ...forms, ...dialog, ...scroll, ...scroll2, ...low];
let failed = 0;
for (const [name, fn] of tests) {
  try {
    await fn();
    console.log(`ok   ${name}`);
  } catch (err) {
    failed += 1;
    console.log(`FAIL ${name}\n${err?.stack ?? err}`);
  }
}
console.log(`\n${tests.length - failed}/${tests.length} passed`);
if (failed > 0) process.exit(1);
