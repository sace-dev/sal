<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../assets/logo/sal-apollo-mark-dark.svg" />
  <img src="../assets/logo/sal-apollo-mark-light.svg" alt="SAL" width="40" />
</picture>

# SAL documentation

Check, prove, test, and build SAL's symbol-addressed core today. Choose a page by what you want to do.

| Section | Reader's goal | Pages |
| --- | --- | --- |
| Tutorials | Learn by running a small program | [Run the ledger](tutorials/FIRST_PROGRAM.md) |
| How-to guides | Build for a target, run tests, or prove contracts | [Multi-target build guide](guides/MULTI_TARGET.md) · [Proving and testing guide](guides/PROVING_AND_TESTING.md) |
| Explanation | Understand the design, proofs, and speed wins | [Philosophy](explanation/PHILOSOPHY.md) · [Concurrency](explanation/CONCURRENCY.md) · [Formal verification](explanation/FORMAL_VERIFICATION.md) · [Safety drives speed](explanation/SAFETY_DRIVES_SPEED.md) |
| Reference | Look up syntax, semantics, contracts, stdlib, or brand assets | [Agent guide (v1.1.7 & Stdlib)](reference/AGENT_GUIDE.md) · [`llms.txt`](../llms.txt) · [Cheat sheet](reference/CHEATSHEET.md) · [Spec](reference/SPEC.md) · [Symbol-store contract](reference/SYMBOL_STORE_CONTRACT.md) · [Apollo brand and logo kit](reference/BRAND.md) |
| Academic papers | Read deep technical papers on SAL's compiler and proofs | [Proof-carrying compilation](papers/PROOF_CARRYING_COMPILATION.md) · [Verified core and SACE](papers/VERIFIED_CORE_AND_SACE.md) |
| Shipped design specs & field notes | Inspect locked compiler/runtime contracts, shipped `--proofs` elision, and dogfood reports | [Multi-target `--proofs` elision (shipped across 10/10 targets)](design/MULTI_TARGET_PROOFS_PLAN.md) · [SAL 1.1.4 `SAL-7` multi-word containers](design/SAL_1_1_4_CONTAINERS.md) · [SAL 1.1.4 direct ownership & uniqueness](design/SAL_1_1_4_OWNERSHIP.md) · [SAL 1.1.4 `Secret<T>` zeroization & tooling](design/SAL_1_1_4_SECRET_AND_TOOLING.md) · [SAL 1.1.5 Standard Library v1 design](design/SAL_1_1_5_STDLIB.md) · [WASM dogfood report (Apollo Breaker 3D)](notes/WASM_DOGFOOD_REPORT.md) |
| Planned design notes | Review post-1.1 web SPA, systems architecture, execution waves, host, UI/HMI, and cryptography plans | [Phase 2 web & SPA plan](design/PHASE_2_WEB_SPA.md) · [Systems architecture plan](design/SYSTEMS_ARCHITECTURE_PLAN.md) · [Pre-bootstrap execution plan](design/PRE_BOOTSTRAP_EXECUTION_PLAN.md) · [Future architecture](design/FUTURE_ARCHITECTURE.md) |

## Where should I start?

- **New to SAL or using an AI coding agent.** Hand [`llms.txt`](../llms.txt) or the [Agent guide](reference/AGENT_GUIDE.md) to your agent, run the [ledger demo](../README.md#try-it-in-30-seconds), and keep the [cheat sheet](reference/CHEATSHEET.md) nearby.
- **Systems engineer.** Pick a [compilation target](../README.md#one-language-10-targets), read [safety drives speed](explanation/SAFETY_DRIVES_SPEED.md), then review [ownership and concurrency](explanation/CONCURRENCY.md).
- **Formal methods.** Start with [proving and testing](guides/PROVING_AND_TESTING.md) and [verification evidence](explanation/FORMAL_VERIFICATION.md) — including `sal emit quint` for exporting SAL state machines to Quint and `sal test --replay <trace.itf.json>` for replaying ITF counterexample traces — then read the [academic papers](papers/PROOF_CARRYING_COMPILATION.md).
- **Contributor.** Read the [symbol-store contract](reference/SYMBOL_STORE_CONTRACT.md) and [SAL agent rules](../AGENTS.md). Use the [documentation skill](../.agents/skills/sal-docs/SKILL.md) when editing docs.

[Project overview](../README.md) · [Roadmap and phase status](ROADMAP.md)
