import SAL.Extract.Rt.Core
import SAL.Extract.Rt.Seq
import SAL.Extract.Rt.Slice
import SAL.Extract.Rt.Signed
import SAL.Extract.Rt.Unsigned
import SAL.Extract.Rt.Wide
import SAL.Extract.Rt.CastWide
import SAL.Extract.Rt.CastSigned
import SAL.Extract.Rt.CastUnsigned
import SAL.Extract.Rt.LeadingWidth
import SAL.Extract.Rt.Tactic

/-!
# `SalRt`: the runtime prelude of `sal emit lean`

Every Lean file `sal emit lean` writes starts with this prelude, inlined (the parts below, in
import order, with their `import` lines dropped) so the file checks with a bare `lean`. The
copies `sal-emit` embeds (`crates/sal-emit/src/emit/rt/lean_rt_*.lean`) must stay
byte-identical to these files; `crates/sal-emit/tests/lean_rt_embed.rs` enforces it.

* `Core` — `SalFault`, `SalResult`, the `bind`/`holds` combinators extracted code is built from.
* `Seq` — array and slice reads/writes with `Int64` indices that trap `.bounds`; `forRange`.
* `Signed`, `Unsigned`, `Wide` — per width: exact value, FIR check predicates, checked operations.
* `CastSigned`, `CastUnsigned`, `CastWide` — checked integer casts (`.cast` when out of range).
* `LeadingWidth` — leading-zero bounds and the shifts at and above the highest set bit.
* `Tactic` — `sal_ok`, the kernel-checked closing tactic of every emitted obligation.

`SAL.Extract.RtBridge` proves the checked operations agree with `SAL.Numeric`.
-/
