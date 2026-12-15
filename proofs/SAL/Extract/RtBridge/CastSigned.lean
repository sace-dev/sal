import SAL.Extract.RtBridge.Core
/-!
# `SalRt` ↔ `SAL.Numeric`: casts from signed sources

Every checked `SalRt` cast agrees with `SAL.Numeric.narrow`: a `.cast` fault exactly when the
value is out of the target range, otherwise the same exact integer.
-/
set_option autoImplicit false

namespace SalRt.Bridge
open SAL.Numeric

local macro "sal_bridge_i_to_u" src:ident srcTy:ident : command =>
  `(
    sal_bridge_cast $src U8  $srcTy .u8
    sal_bridge_cast $src U16 $srcTy .u16
    sal_bridge_cast $src U32 $srcTy .u32
    sal_bridge_cast $src U64 $srcTy .u64
  )

sal_bridge_cast I8  I16 Int8  .i16
sal_bridge_cast I8  I32 Int8  .i32
sal_bridge_cast I8  I64 Int8  .i64
sal_bridge_i_to_u I8 Int8
sal_bridge_cast I16 I8  Int16 .i8
sal_bridge_cast I16 I32 Int16 .i32
sal_bridge_cast I16 I64 Int16 .i64
sal_bridge_i_to_u I16 Int16
sal_bridge_cast I32 I8  Int32 .i8
sal_bridge_cast I32 I16 Int32 .i16
sal_bridge_cast I32 I64 Int32 .i64
sal_bridge_i_to_u I32 Int32
sal_bridge_cast I64 I8  Int64 .i8
sal_bridge_cast I64 I16 Int64 .i16
sal_bridge_cast I64 I32 Int64 .i32
sal_bridge_i_to_u I64 Int64

end SalRt.Bridge
