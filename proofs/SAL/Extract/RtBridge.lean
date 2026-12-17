import SAL.Extract.RtBridge.Core
import SAL.Extract.RtBridge.Signed
import SAL.Extract.RtBridge.Unsigned
import SAL.Extract.RtBridge.CastSigned
import SAL.Extract.RtBridge.CastUnsigned
import SAL.Extract.RtBridge.Decimal
import SAL.Extract.RtBridge.DecimalConverse
import SAL.Extract.RtBridge.DecimalIff
import SAL.Extract.RtBridge.Seq
import SAL.Extract.RtBridge.OwnAdt

/-!
# `SalRt` agrees with `SAL.Numeric`

For all eight integer widths: `add`, `sub`, `mul`, `div`, `rem` of `SalRt` agree with
`SAL.Numeric.checkedAdd` … `checkedRem`, and all 56 checked casts agree with
`SAL.Numeric.narrow` — the same exact integer, or the corresponding fault (`faultOf`). Decimals
extract as exact fixed-point integers that agree with `SAL.Numeric.decAdd` … `decNeg` and the
value order (`SAL.Extract.RtBridge.Decimal`), and the extracted overflow checks hold exactly
when `decAdd`, `decSub`, `decMul` succeed (`SAL.Extract.RtBridge.DecimalIff`). `FIR` 3.2
sequences extract as Lean `List`s whose operations are the runtime `Array` accessors
(`SAL.Extract.RtBridge.Seq`). `FIR` 3.3 recursive choices extract as Lean `inductive`s whose
values are what the copy-on-write `Own<T>` heap decodes to: uniquely on an acyclic heap,
unchanged by `clone`, and functionally updated by `makeUnique` + write
(`SAL.Extract.RtBridge.OwnAdt`).
So a property kernel-checked against extracted code is a property of SAL's semantics.
-/
