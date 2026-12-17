---
name: sal-docs
description: Write, review, or reorganize SAL technical and product documentation. Use for the README, roadmap, tutorials, guides, explanations, reference pages, papers, design notes, and verification claims.
---

# Write SAL documentation

Start with the reader's goal. Identify what works today, the shortest way to try it, and the source that backs each claim. Read the [documentation hub](../../../docs/README.md) to find the canonical page before adding a page.

## Give each page one job

| Reader's question | Category | Home | Canonical pages |
| --- | --- | --- | --- |
| How do I learn this? | Tutorial | `docs/tutorials/` | `FIRST_PROGRAM.md` |
| How do I get this done? | How-to guide | `docs/guides/` | `MULTI_TARGET.md`, `PROVING_AND_TESTING.md` |
| Why does SAL work this way? | Explanation | `docs/explanation/` | `PHILOSOPHY.md`, `CONCURRENCY.md`, `FORMAL_VERIFICATION.md`, `SAFETY_DRIVES_SPEED.md` |
| What exactly is supported? | Reference | `docs/reference/` | `AGENT_GUIDE.md`, `CHEATSHEET.md`, `SPEC.md`, `SYMBOL_STORE_CONTRACT.md`, `BRAND.md` |
| How do the proofs and compiler work in depth? | Academic papers | `docs/papers/` | `PROOF_CARRYING_COMPILATION.md`, `VERIFIED_CORE_AND_SACE.md` |
| What is planned for future hosts or crypto? | Planned design notes | `docs/design/` | `FUTURE_ARCHITECTURE.md` (plus phase/feature design plans) |
| Where do working research notes live? | Working notes | `docs/notes/` | Internal engineering and research notes |

The root `README.md` owns the product pitch, a runnable example, scorecard, and navigation. `docs/README.md` routes readers by goal. `docs/ROADMAP.md` owns phase status and future commitments. Keep these entry points brief and link to the page that owns the detail.

Choose one category per page and link out for background or procedures. When moving or removing a page, update all inbound links in the same commit and delete the superseded copy. Keep every page reachable from the hub or a page it links to.
## Lead with the outcome

- Follow Google Developer Documentation's task-oriented structure, Stripe's runnable examples, and TigerBeetle's precision about system guarantees. Write short, active sentences and use concrete terms.
- Lead with why the reader should care. On entry points and hands-on pages, put a runnable command or complete example within the first 20 seconds of reading, with expected output right beside it.
- Verify every claim against live code; label unshipped work with its target phase (for example, `Phase 1.1 remaining`, `Phase 2`, or `Phase 3`). Explain that `.sal` text is a projection while symbols carry identity and dependencies. State target-specific limits where they matter.
- Report measured numbers with the commit or run, units, and evidence. Separate unbounded Lean theorems, bounded Quint/Apalache checks, simulations, and burn-in runs. Update totals only when backed by verified artifacts.

## Use the Apollo assets

Center a dark/light `<picture>` in the root README with `assets/logo/sal-apollo-banner-dark.svg` and `assets/logo/sal-apollo-banner-light.svg`. Use the compact mark on documentation pages, adjusting relative path depth (`../assets/...` at `docs/*.md`, `../../assets/...` in `docs/*/*.md`):

```html
<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/logo/sal-apollo-mark-dark.svg" />
  <img src="../../assets/logo/sal-apollo-mark-light.svg" alt="SAL" width="40" />
</picture>
```

Use the Apollo palette for accents and Shields.io badges: slate `#171B20`, cream `#F4EBD9`, terracotta `#D86036`, ochre `#C99536`, and teal `#477F91`. Keep diagrams legible in both light and dark themes.

## Verify before publishing

- [ ] Resolve every relative link, heading anchor, and HTML `src`/`srcset` path against the live `docs/` tree. Update inbound links whenever a page or heading moves.
- [ ] Check every Mermaid diagram. Use descriptive node IDs (`symGraph`, `checkedCore`) and keep reserved words (`graph`, `end`, `subgraph`) out of node IDs.
- [ ] Verify every live SAL code block on the SACE server via `sgp test -- cargo run -q -p sal-cli -- check <projection.sal>` (plus `fmt --check`/`test`/`prove`/`emit` where shown) — never mirror to `/tmp` or run local macOS `cargo` builds (see `AGENTS.md`). Label any planned syntax with its target phase.
- [ ] Trace each number and guarantee to named evidence matching scope, backend, and commit/run.
- [ ] Respect `sace.toml` hard caps: keep every file at or below 430 lines (`max_container_lines = 450`) and every Markdown heading section and preamble at or below 110 lines (`max_symbol_lines = 120`). Run `sgp diff --validate` before committing to SAL `main`.
