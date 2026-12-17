// Self-contained Node tests for the built-in `sal-gpu` island (gpu*.mjs, apollo_gpu.css; zero npm deps).
// Run: node packages/sal-web/tests/gpu_test.mjs
import { cases as renderCases } from "./gpu_cases.mjs";
import { cases as islandCases } from "./gpu_cases_island.mjs";
import { cases as inputCases } from "./gpu_cases_input.mjs";

const all = [...renderCases, ...islandCases, ...inputCases];
let failed = 0;
for (const { name, fn } of all) {
  try {
    await fn();
    console.log(`ok - ${name}`);
  } catch (err) {
    failed += 1;
    console.log(`not ok - ${name}\n  ${err?.stack ?? err}`);
  }
}
console.log(`\n${all.length - failed}/${all.length} passed`);
if (failed) process.exitCode = 1;
