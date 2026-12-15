const SAL_DEC_MAX_COEFF = 9999999999999999999999999999999999n;
const SAL_DEC_MAX_SCALE = 28;
function salDecMk(m, s) {
  if (m === 0n) return { m: 0n, s: 0 };
  while (s > 0 && m % 10n === 0n) { m /= 10n; s -= 1; }
  if (s < 0 || s > SAL_DEC_MAX_SCALE) throw new RangeError("SAL decimal scale overflow");
  const abs = m < 0n ? -m : m;
  if (abs > SAL_DEC_MAX_COEFF) throw new RangeError("SAL decimal overflow");
  return { m, s };
}
function salDecAdd(a, b) {
  const s = a.s >= b.s ? a.s : b.s;
  return salDecMk(a.m * (10n ** BigInt(s - a.s)) + b.m * (10n ** BigInt(s - b.s)), s);
}
function salDecSub(a, b) { return salDecAdd(a, { m: -b.m, s: b.s }); }
function salDecMul(a, b) { return salDecMk(a.m * b.m, a.s + b.s); }
function salDecNeg(a) { return { m: -a.m, s: a.s }; }
function salDecCmp(a, b) {
  const s = a.s >= b.s ? a.s : b.s;
  const am = a.m * (10n ** BigInt(s - a.s));
  const bm = b.m * (10n ** BigInt(s - b.s));
  return am < bm ? -1 : am > bm ? 1 : 0;
}
function salDecFromInt(v) { return salDecMk(v, 0); }
function salDecFromScaled(m, s) {
  if (s < 0n || s > BigInt(SAL_DEC_MAX_SCALE)) throw new RangeError("SAL decimal scale out of range");
  if ((m < 0n ? -m : m) > SAL_DEC_MAX_COEFF) throw new RangeError("SAL decimal overflow");
  return { m, s: Number(s) };
}
function salDecMantissa(d) { return salChk(d.m, -9223372036854775808n, 9223372036854775807n); }
function salDecParse(str) {
  const m = /^([+-]?)(\d+)(?:\.(\d+))?(?:[eE]([+-]?\d+))?$/.exec(str.trim());
  if (!m) throw new RangeError("SAL invalid decimal: " + str);
  const frac = m[3] || "";
  const exp = m[4] ? Number(m[4]) : 0;
  let digits = BigInt(m[2] + frac);
  if (m[1] === "-") digits = -digits;
  let scale = frac.length - exp;
  if (scale < 0) {
    if (-scale > 34 && digits !== 0n) throw new RangeError("SAL decimal overflow");
    digits *= 10n ** BigInt(-scale);
    scale = 0;
  }
  return salDecMk(digits, scale);
}
function salDecFromFloat(v) {
  if (!Number.isFinite(v)) throw new RangeError("SAL float-to-decimal out of range");
  const t = salDecParse(String(v)), mag = Math.abs(v);
  if (t.m === 0n) return t;
  // `String(v)` breaks an exact tie between two shortest candidates toward the even one; the
  // native runtime (Rust's shortest `Display`) takes the upper one.
  let digits = t.m < 0n ? -t.m : t.m, k = -t.s;
  while (digits % 10n === 0n) { digits /= 10n; k += 1; }
  const b = new DataView(new ArrayBuffer(8));
  b.setFloat64(0, mag);
  const ex = (b.getUint32(0) >>> 20) & 0x7ff;
  let m = (BigInt(b.getUint32(0) & 0xfffff) << 32n) | BigInt(b.getUint32(4));
  if (ex !== 0) m |= 1n << 52n;
  const p2 = (ex === 0 ? 1 : ex) - 1074;
  let lhs = m, rhs = 2n * digits + 1n;
  if (p2 >= 0) lhs <<= BigInt(p2); else rhs <<= BigInt(-p2);
  if (k >= 0) rhs *= 10n ** BigInt(k); else lhs *= 10n ** BigInt(-k);
  if (lhs !== rhs || Number(`${digits + 1n}e${k}`) !== mag) return t;
  return salDecParse(`${v < 0 ? "-" : ""}${digits + 1n}e${k}`);
}
function salDecToInt(d, min, max) {
  const trunc = d.s === 0 ? d.m : d.m / (10n ** BigInt(d.s));
  return salChk(trunc, min, max);
}
function salDecToFloat(d) {
  if (d.m === 0n) return 0;
  const neg = d.m < 0n;
  const digits = (neg ? -d.m : d.m).toString();
  let str;
  if (d.s === 0) str = digits;
  else if (digits.length <= d.s) str = "0." + "0".repeat(d.s - digits.length) + digits;
  else str = digits.slice(0, digits.length - d.s) + "." + digits.slice(digits.length - d.s);
  return Number(neg ? "-" + str : str);
}
