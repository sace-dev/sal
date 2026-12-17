private func salDiv<T: FixedWidthInteger>(_ a: T, _ b: T) -> T {
    let r = a.dividedReportingOverflow(by: b)
    if r.overflow { preconditionFailure("SAL integer division overflow or division by zero") }
    return r.partialValue
}
private func salRem<T: FixedWidthInteger>(_ a: T, _ b: T) -> T {
    let r = a.remainderReportingOverflow(dividingBy: b)
    if r.overflow { preconditionFailure("SAL integer remainder overflow or division by zero") }
    return r.partialValue
}
private func salCount<C: BinaryInteger>(_ n: C, _ bits: Int) -> Int {
    guard n >= 0 && n < bits else { preconditionFailure("SAL shift count out of range") }
    return Int(n)
}
private func salShl<T: FixedWidthInteger, C: BinaryInteger>(_ a: T, _ n: C) -> T { return a &<< salCount(n, T.bitWidth) }
private func salShr<T: FixedWidthInteger, C: BinaryInteger>(_ a: T, _ n: C) -> T { return a &>> salCount(n, T.bitWidth) }
private func salRot<T: FixedWidthInteger, C: BinaryInteger>(_ a: T, _ n: C, left: Bool) -> T {
    return salRotBits(a, salCount(n, T.bitWidth), left: left)
}
private func salRotBits<T: FixedWidthInteger>(_ a: T, _ c: Int, left: Bool) -> T {
    if c == 0 { return a }
    let u = T.Magnitude(truncatingIfNeeded: a)
    let r = left ? (u &<< c) | (u &>> (T.bitWidth - c)) : (u &>> c) | (u &<< (T.bitWidth - c))
    return T(truncatingIfNeeded: r)
}
private func salIdx<C: BinaryInteger>(_ i: C, _ n: Int) -> Int {
    guard i >= 0 && i < n else { preconditionFailure("SAL array index out of bounds") }
    return Int(i)
}
private func salStrByteAt(_ s: String, _ i: Int64) -> Int64 {
    let bytes = Array(s.utf8)
    guard i >= 0 && i < Int64(bytes.count) else { preconditionFailure("SAL string index out of bounds") }
    return Int64(bytes[Int(i)])
}
private func salStrCmp(_ a: String, _ b: String) -> Int {
    if a.utf8.elementsEqual(b.utf8) { return 0 }
    return a.utf8.lexicographicallyPrecedes(b.utf8) ? -1 : 1
}
