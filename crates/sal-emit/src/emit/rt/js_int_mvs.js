function salChk(v, min, max) {
  if (v < min || v > max) throw new RangeError("SAL integer overflow");
  return v;
}
function salAdd(a, b, min, max) { return salChk(a + b, min, max); }
function salSub(a, b, min, max) { return salChk(a - b, min, max); }
function salMul(a, b, min, max) { return salChk(a * b, min, max); }
function salDiv(a, b, min, max) {
  if (b === 0n) throw new RangeError("SAL division by zero");
  return salChk(a / b, min, max);
}
function salRem(a, b, min, max) {
  if (b === 0n) throw new RangeError("SAL division by zero");
  if (min < 0n && a === min && b === -1n) throw new RangeError("SAL integer overflow");
  return salChk(a % b, min, max);
}
function salNeg(a, min, max) { return salChk(-a, min, max); }
function salCastInt(v, min, max) { return salChk(v, min, max); }
function salFloatToInt(v, min, max) {
  if (!Number.isFinite(v)) throw new RangeError("SAL float-to-int out of range");
  return salChk(BigInt(Math.trunc(v)), min, max);
}
function salClone(v) {
  if (v === null || typeof v !== "object") return v;
  if (Array.isArray(v)) return v.map(salClone);
  const out = {};
  for (const k of Object.keys(v)) out[k] = salClone(v[k]);
  return out;
}
function salAssignObj(dst, src) {
  if (dst === src) return;
  for (const k of Object.keys(dst)) delete dst[k];
  Object.assign(dst, salClone(src));
}
const SAL_SLICE = Symbol("salSlice");
function salTagSlice(s) { s[SAL_SLICE] = true; return s; }
function salStrCmp(a, b) {
  if (a === b) return 0;
  const x = new TextEncoder().encode(a), y = new TextEncoder().encode(b);
  const n = Math.min(x.length, y.length);
  for (let i = 0; i < n; i++) if (x[i] !== y[i]) return x[i] - y[i];
  return x.length - y.length;
}
function salEq(a, b) {
  if (a === null || b === null || typeof a !== "object" || typeof b !== "object") return a === b;
  if (a[SAL_SLICE] || b[SAL_SLICE]) {
    if (!a[SAL_SLICE] || !b[SAL_SLICE] || a.n !== b.n) return false;
    for (let i = 0; i < a.n; i++) if (!salEq(a.b[a.o + i], b.b[b.o + i])) return false;
    return true;
  }
  const ka = Object.keys(a), kb = Object.keys(b);
  if (ka.length !== kb.length) return false;
  for (const k of ka) {
    if (!Object.prototype.hasOwnProperty.call(b, k) || !salEq(a[k], b[k])) return false;
  }
  return true;
}
function salWrap(v, bits, signed) { return signed ? BigInt.asIntN(bits, v) : BigInt.asUintN(bits, v); }
function salCount(n, bits) {
  if (n < 0n || n >= BigInt(bits)) throw new RangeError("SAL shift count out of range");
  return n;
}
function salShl(a, n, bits, signed) { return salWrap(a << salCount(n, bits), bits, signed); }
function salShr(a, n, bits) { return a >> salCount(n, bits); }
function salRot(a, n, bits, signed, left) {
  const c = salCount(n, bits), b = BigInt(bits), u = BigInt.asUintN(bits, a);
  const r = left ? (u << c) | (u >> ((b - c) % b)) : (u >> c) | (u << ((b - c) % b));
  return salWrap(r, bits, signed);
}
function salPopCount(a, bits) {
  let u = BigInt.asUintN(bits, a), c = 0n;
  while (u) { u &= u - 1n; c++; }
  return c;
}
function salCountZeros(a, bits, leading) {
  const u = BigInt.asUintN(bits, a);
  if (u === 0n) return BigInt(bits);
  const n = leading ? u : (u & -u);
  const length = n.toString(2).length;
  return BigInt(leading ? bits - length : length - 1);
}
function salIndex(i, n) {
  if (i < 0n || i >= BigInt(n)) throw new RangeError("SAL array index out of bounds");
  return Number(i);
}
function salSet(a, i, v, n) { a[salIndex(i, n)] = v; }
function salSliceSet(s, i, v) { s.b[s.o + salIndex(i, s.n)] = v; }
const SAL_TRAPS = ["", "SAL integer overflow", "SAL division by zero", "SAL cast out of range",
  "SAL contract violation", "SAL array index out of bounds", "SAL assertion failed"];
function salTrap(code) {
  const msg = SAL_TRAPS[code] || "SAL trap";
  throw code === 4 || code === 6 ? new Error(msg) : new RangeError(msg);
}
function salExtern(name) {
  const f = Object.hasOwn(globalThis, name) ? globalThis[name] : undefined;
  if (typeof f !== "function") throw new Error("SAL extern `" + name + "` is not provided by the host");
  return f;
}
