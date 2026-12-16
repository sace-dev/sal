// Framebuffer renderers for SAL WASM modules:
// 1) Direct RGBA linear-memory view (zero-copy Uint8ClampedArray -> ImageData)
// 2) Palette-indexed horizontal band streaming (Uint8Array -> Uint32Array LUT)

export function packColorAbgr(entry, paletteFormat = "rgb24") {
  if (Array.isArray(entry) || ArrayBuffer.isView(entry)) {
    const [r = 0, g = 0, b = 0, a = 255] = entry;
    return (((a & 255) << 24) | ((b & 255) << 16) | ((g & 255) << 8) | (r & 255)) >>> 0;
  }
  const c = entry >>> 0;
  if (paletteFormat === "abgr32") return c;
  if (paletteFormat === "rgba32") {
    return (((c & 255) << 24) | (((c >>> 8) & 255) << 16) | (((c >>> 16) & 255) << 8) | ((c >>> 24) & 255)) >>> 0;
  }
  return ((255 << 24) | ((c & 255) << 16) | (((c >>> 8) & 255) << 8) | ((c >>> 16) & 255)) >>> 0;
}

function resolvePaletteSampler(sal, paletteFn) {
  if (typeof paletteFn === "function") return (idx) => paletteFn(sal, idx);
  if (typeof paletteFn === "string") {
    if (typeof sal?.[paletteFn] !== "function") throw new TypeError(`SAL export not found for paletteFn: ${paletteFn}`);
    return (idx) => sal[paletteFn](idx);
  }
  if (Array.isArray(paletteFn) || ArrayBuffer.isView(paletteFn)) return (idx) => paletteFn[idx] ?? 0;
  throw new TypeError("Palette band rendering requires paletteFn (function, export name, or array)");
}

function resolveRenderFn(sal, fnOrName, name, wrapExport) {
  if (typeof fnOrName === "string") {
    const fn = sal?.[fnOrName];
    if (typeof fn !== "function") throw new TypeError(`SAL export not found for ${name}: ${fnOrName}`);
    return wrapExport(fn);
  }
  if (typeof fnOrName === "function") return (...args) => fnOrName(sal, ...args);
  throw new TypeError(`${name} must be a function or SAL export name`);
}

function assertDims(width, height) {
  if (!(Number.isInteger(width) && width > 0 && Number.isInteger(height) && height > 0)) {
    throw new RangeError("Renderer requires positive integer width and height");
  }
}

const isValidPtr = (ptr, needed, byteLen) => Number.isInteger(ptr) && ptr >= 0 && ptr + needed <= byteLen;

export function createRgbaRenderer({ ctx, width, height, sal, renderRgbaFn, rgbaPtr }) {
  assertDims(width, height);
  const invoke = resolveRenderFn(sal, renderRgbaFn, "renderRgbaFn", (fn) => (s) => (s === undefined ? fn() : fn(s)));
  const byteLength = width * height * 4;
  let cachedBuffer = null, cachedPtr = -1, cachedImage = null;

  return (statePtr) => {
    const ptr = invoke(statePtr) ?? rgbaPtr;
    if (!Number.isInteger(ptr) || ptr < 0) return;
    const memory = sal?.memory;
    if (!memory?.buffer) throw new Error("Direct RGBA rendering requires exported WASM linear memory (`sal.memory`)");
    if (!isValidPtr(ptr, byteLength, memory.buffer.byteLength)) return;
    if (memory.buffer !== cachedBuffer || ptr !== cachedPtr) {
      cachedImage = new ImageData(new Uint8ClampedArray(memory.buffer, ptr, byteLength), width, height);
      cachedBuffer = memory.buffer;
      cachedPtr = ptr;
    }
    ctx.putImageData(cachedImage, 0, 0);
  };
}

export function createBandRenderer({
  ctx, width, height, sal, renderBandFn, paletteFn,
  paletteSize = 256, paletteFormat = "rgb24", bandHeight = Math.min(32, height), dynamicPalette = false,
}) {
  assertDims(width, height);
  if (!Number.isInteger(paletteSize) || paletteSize < 1) {
    throw new RangeError("createBandRenderer requires positive integer paletteSize");
  }
  const invoke = resolveRenderFn(sal, renderBandFn, "renderBandFn", (fn) => (s, y, r) =>
    s === undefined ? fn(y, r) : fn(s, y, r),
  );
  const samplePalette = resolvePaletteSampler(sal, paletteFn);
  const lut = new Uint32Array(paletteSize);
  const refreshLut = () => {
    for (let i = 0; i < lut.length; i += 1) lut[i] = packColorAbgr(samplePalette(i), paletteFormat);
  };
  refreshLut();

  const image = ctx.createImageData(width, height);
  const dst32 = new Uint32Array(image.data.buffer);
  const rawBand = Number.isFinite(bandHeight) ? Math.floor(bandHeight) : Math.min(32, height);
  const step = Math.max(1, Math.min(height, rawBand));
  const isPow2 = (paletteSize & (paletteSize - 1)) === 0;
  const mask = paletteSize - 1;

  return (statePtr) => {
    const memory = sal?.memory;
    if (!memory?.buffer) throw new Error("Band rendering requires exported WASM linear memory (`sal.memory`)");
    if (dynamicPalette) refreshLut();
    for (let y = 0; y < height; y += step) {
      const rows = Math.min(step, height - y);
      const bandPtr = invoke(statePtr, y, rows);
      if (!isValidPtr(bandPtr, width * rows, memory.buffer.byteLength)) continue;
      const src = new Uint8Array(memory.buffer, bandPtr, width * rows);
      const offset = y * width;
      if (isPow2) for (let i = 0; i < src.length; i += 1) dst32[offset + i] = lut[src[i] & mask];
      else for (let i = 0; i < src.length; i += 1) dst32[offset + i] = lut[src[i] % paletteSize];
    }
    ctx.putImageData(image, 0, 0);
  };
}
