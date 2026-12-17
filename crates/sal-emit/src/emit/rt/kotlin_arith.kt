private fun salCheckSigned(v: Long, min: Long, max: Long): Long {
    if (v < min || v > max) throw ArithmeticException("SAL integer overflow")
    return v
}
private fun salCheckUnsigned(v: Long, max: Long): Long {
    if (v < 0L || v > max) throw ArithmeticException("SAL unsigned integer overflow")
    return v
}
private fun salAddI64(a: Long, b: Long): Long = Math.addExact(a, b)
private fun salSubI64(a: Long, b: Long): Long = Math.subtractExact(a, b)
private fun salMulI64(a: Long, b: Long): Long = Math.multiplyExact(a, b)
private fun salDivI64(a: Long, b: Long): Long {
    if (b == 0L || (a == Long.MIN_VALUE && b == -1L)) throw ArithmeticException("SAL I64 div overflow/zero")
    return a / b
}
private fun salRemI64(a: Long, b: Long): Long {
    if (b == 0L || (a == Long.MIN_VALUE && b == -1L)) throw ArithmeticException("SAL I64 rem overflow/zero")
    return a % b
}
private fun salNegI64(a: Long): Long = Math.negateExact(a)
private fun salAddI32(a: Int, b: Int): Int = Math.addExact(a, b)
private fun salSubI32(a: Int, b: Int): Int = Math.subtractExact(a, b)
private fun salMulI32(a: Int, b: Int): Int = Math.multiplyExact(a, b)
private fun salDivI32(a: Int, b: Int): Int {
    if (b == 0 || (a == Int.MIN_VALUE && b == -1)) throw ArithmeticException("SAL I32 div overflow/zero")
    return a / b
}
private fun salRemI32(a: Int, b: Int): Int {
    if (b == 0 || (a == Int.MIN_VALUE && b == -1)) throw ArithmeticException("SAL I32 rem overflow/zero")
    return a % b
}
private fun salNegI32(a: Int): Int = Math.negateExact(a)
private fun salAddI16(a: Short, b: Short): Short = salCheckSigned(a.toLong() + b.toLong(), -32768L, 32767L).toShort()
private fun salSubI16(a: Short, b: Short): Short = salCheckSigned(a.toLong() - b.toLong(), -32768L, 32767L).toShort()
private fun salMulI16(a: Short, b: Short): Short = salCheckSigned(a.toLong() * b.toLong(), -32768L, 32767L).toShort()
private fun salDivI16(a: Short, b: Short): Short {
    if (b.toInt() == 0 || (a == Short.MIN_VALUE && b.toInt() == -1)) throw ArithmeticException("SAL I16 div overflow/zero")
    return (a.toInt() / b.toInt()).toShort()
}
private fun salRemI16(a: Short, b: Short): Short {
    if (b.toInt() == 0 || (a == Short.MIN_VALUE && b.toInt() == -1)) throw ArithmeticException("SAL I16 rem overflow/zero")
    return (a.toInt() % b.toInt()).toShort()
}
private fun salNegI16(a: Short): Short = salCheckSigned(-a.toLong(), -32768L, 32767L).toShort()
private fun salAddI8(a: Byte, b: Byte): Byte = salCheckSigned(a.toLong() + b.toLong(), -128L, 127L).toByte()
private fun salSubI8(a: Byte, b: Byte): Byte = salCheckSigned(a.toLong() - b.toLong(), -128L, 127L).toByte()
private fun salMulI8(a: Byte, b: Byte): Byte = salCheckSigned(a.toLong() * b.toLong(), -128L, 127L).toByte()
private fun salDivI8(a: Byte, b: Byte): Byte {
    if (b.toInt() == 0 || (a == Byte.MIN_VALUE && b.toInt() == -1)) throw ArithmeticException("SAL I8 div overflow/zero")
    return (a.toInt() / b.toInt()).toByte()
}
private fun salRemI8(a: Byte, b: Byte): Byte {
    if (b.toInt() == 0 || (a == Byte.MIN_VALUE && b.toInt() == -1)) throw ArithmeticException("SAL I8 rem overflow/zero")
    return (a.toInt() % b.toInt()).toByte()
}
private fun salNegI8(a: Byte): Byte = salCheckSigned(-a.toLong(), -128L, 127L).toByte()
private fun salAddU8(a: UByte, b: UByte): UByte = salCheckUnsigned(a.toLong() + b.toLong(), 255L).toUByte()
private fun salSubU8(a: UByte, b: UByte): UByte = salCheckUnsigned(a.toLong() - b.toLong(), 255L).toUByte()
private fun salMulU8(a: UByte, b: UByte): UByte = salCheckUnsigned(a.toLong() * b.toLong(), 255L).toUByte()
private fun salDivU8(a: UByte, b: UByte): UByte { if (b == 0u.toUByte()) throw ArithmeticException("SAL U8 div0"); return (a / b).toUByte() }
private fun salRemU8(a: UByte, b: UByte): UByte { if (b == 0u.toUByte()) throw ArithmeticException("SAL U8 rem0"); return (a % b).toUByte() }
private fun salAddU16(a: UShort, b: UShort): UShort = salCheckUnsigned(a.toLong() + b.toLong(), 65535L).toUShort()
private fun salSubU16(a: UShort, b: UShort): UShort = salCheckUnsigned(a.toLong() - b.toLong(), 65535L).toUShort()
private fun salMulU16(a: UShort, b: UShort): UShort = salCheckUnsigned(a.toLong() * b.toLong(), 65535L).toUShort()
private fun salDivU16(a: UShort, b: UShort): UShort { if (b == 0u.toUShort()) throw ArithmeticException("SAL U16 div0"); return (a / b).toUShort() }
private fun salRemU16(a: UShort, b: UShort): UShort { if (b == 0u.toUShort()) throw ArithmeticException("SAL U16 rem0"); return (a % b).toUShort() }
private fun salAddU32(a: UInt, b: UInt): UInt = salCheckUnsigned(a.toLong() + b.toLong(), 4294967295L).toUInt()
private fun salSubU32(a: UInt, b: UInt): UInt = salCheckUnsigned(a.toLong() - b.toLong(), 4294967295L).toUInt()
private fun salMulU32(a: UInt, b: UInt): UInt {
    val p = a.toULong() * b.toULong()
    if (p > 4294967295uL) throw ArithmeticException("SAL U32 mul overflow")
    return p.toUInt()
}
private fun salDivU32(a: UInt, b: UInt): UInt { if (b == 0u) throw ArithmeticException("SAL U32 div0"); return a / b }
private fun salRemU32(a: UInt, b: UInt): UInt { if (b == 0u) throw ArithmeticException("SAL U32 rem0"); return a % b }
private fun salAddU64(a: ULong, b: ULong): ULong { val r = a + b; if (r < a) throw ArithmeticException("SAL U64 add overflow"); return r }
private fun salSubU64(a: ULong, b: ULong): ULong { if (a < b) throw ArithmeticException("SAL U64 underflow"); return a - b }
private fun salMulU64(a: ULong, b: ULong): ULong { if (b != 0uL && a > ULong.MAX_VALUE / b) throw ArithmeticException("SAL U64 mul overflow"); return a * b }
private fun salDivU64(a: ULong, b: ULong): ULong { if (b == 0uL) throw ArithmeticException("SAL U64 div0"); return a / b }
private fun salRemU64(a: ULong, b: ULong): ULong { if (b == 0uL) throw ArithmeticException("SAL U64 rem0"); return a % b }
private fun salSignedToU64(v: Long): ULong { if (v < 0L) throw ArithmeticException("SAL cast out of range"); return v.toULong() }
private fun salU64ToSigned(v: ULong, max: Long): Long { if (v > max.toULong()) throw ArithmeticException("SAL cast out of range"); return v.toLong() }
private fun salU64ToUnsigned(v: ULong, max: ULong): ULong { if (v > max) throw ArithmeticException("SAL cast out of range"); return v }
private fun salFloatToSigned(v: Double, lo: Double, loInc: Boolean, hi: Double): Long {
    if (v.isNaN() || v.isInfinite() || !(if (loInc) v >= lo else v > lo) || !(v < hi)) throw ArithmeticException("SAL float cast out of range")
    return v.toLong()
}
private fun salFloatToU64(v: Double): ULong {
    if (v.isNaN() || v.isInfinite() || !(v > -1.0) || !(v < 18446744073709551616.0)) throw ArithmeticException("SAL float cast out of range")
    if (v < 0.0) return 0uL
    return if (v < 9223372036854775808.0) v.toLong().toULong() else (v - 9223372036854775808.0).toLong().toULong() + 9223372036854775808uL
}
private fun salCount(n: Long, bits: Int): Int {
    if (n < 0L || n >= bits.toLong()) throw ArithmeticException("SAL shift count out of range")
    return n.toInt()
}
private fun salShl(a: Long, n: Long, bits: Int): Long = a shl salCount(n, bits)
private fun salShr(a: Long, n: Long, bits: Int, signed: Boolean): Long {
    val c = salCount(n, bits)
    return if (signed) a shr c else a ushr c
}
private fun salRot(a: Long, n: Long, bits: Int, left: Boolean): Long = salRotRaw(a, salCount(n, bits), bits, left)
private fun salRotRaw(a: Long, c: Int, bits: Int, left: Boolean): Long {
    val u = if (bits == 64) a else a and ((1L shl bits) - 1L)
    val back = (bits - c) % bits
    return if (left) (u shl c) or (u ushr back) else (u ushr c) or (u shl back)
}
private fun salIdx(i: Long, n: Int): Int {
    if (i < 0L || i >= n.toLong()) throw IndexOutOfBoundsException("SAL array index out of bounds")
    return i.toInt()
}
