import SAL.Extract.Rt.Core
import SAL.Extract.Rt.Seq
import SAL.Extract.Rt.Slice
import SAL.Extract.Rt.List
import SAL.Extract.Rt.Signed
import SAL.Extract.Rt.Unsigned
import SAL.Extract.Rt.Wide
import SAL.Extract.Rt.CastWide
import SAL.Extract.Rt.CastSigned
import SAL.Extract.Rt.CastUnsigned
import SAL.Extract.Rt.LeadingWidth
import SAL.Extract.Rt.Decimal
import SAL.Extract.Rt.Tactic

/-!
# `SalRt`: the runtime prelude of `sal emit lean`

Every Lean file `sal emit lean` writes starts with this prelude, inlined (the parts below, in
import order, with their `import` lines dropped) so the file checks with a bare `lean`.
`sal-emit` reads these very files (`include_str!` in `crates/sal-emit/src/emit/lean.rs`): there
is no second copy, and `crates/sal-emit/tests/lean_rt_embed.rs` pins the order to the imports.

* `Core` — `SalFault`, `SalResult`, the `bind`/`holds` combinators extracted code is built from.
* `Seq` — array and slice reads/writes with `Int64` indices that trap `.bounds`; `forRange`.
* `Slice` — slice stores and the read-after-write lemmas of slices.
* `List` — `FIR` 3.2 `List<T>` / `Bytes` / `String` as Lean `List`s (push, set, slice lemmas).
* `Signed`, `Unsigned`, `Wide` — per width: exact value, FIR check predicates, checked operations.
* `CastSigned`, `CastUnsigned`, `CastWide` — checked integer casts (`.cast` when out of range).
* `LeadingWidth` — leading-zero bounds and the shifts at and above the highest set bit.
* `Decimal` — `Decimal128` as an exact fixed-point `Int` and its `decFits` / `decMulOk` checks.
* `Tactic` — `sal_ok`, the kernel-checked closing tactic of every emitted obligation.

`SAL.Extract.RtBridge` proves the checked operations agree with `SAL.Numeric`.
-/
