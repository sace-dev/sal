// Self-contained Node tests for packages/sal-web/{cmds,cmds_ux,cmds_shortcuts,cmds_realtime,islands,app}.mjs (zero npm deps).
// Run: node packages/sal-web/tests/cmds_test.mjs
import { cases as appCases } from "./app_cases.mjs";
import { cases as appDomCases } from "./app_dom_cases.mjs";
import { cases as cmdCases } from "./cmds_cases.mjs";
import { cases as cmdCases2 } from "./cmds_cases2.mjs";
import { cases as islandCases } from "./islands_cases.mjs";
import { cases as cmdAudit } from "./cmds_cases_audit.mjs";
import { cases as chunkAudit } from "./chunks_cases_audit.mjs";
import { cases as appAudit } from "./app_cases_audit.mjs";
import { cases as appState } from "./app_cases_state.mjs";
import { cases as uxCases } from "./cmds_cases_ux.mjs";
import { cases as keyCases } from "./cmds_cases_keys.mjs";
import { cases as rtCases } from "./cmds_cases_rt.mjs";
import { cases as lowCases } from "./cmds_cases_low.mjs";

const all = [...cmdCases, ...cmdCases2, ...islandCases, ...appCases, ...appDomCases, ...cmdAudit, ...chunkAudit, ...appAudit,
  ...appState, ...uxCases, ...keyCases, ...rtCases, ...lowCases];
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
