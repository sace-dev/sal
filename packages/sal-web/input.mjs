// Global window pointer/touch/keyboard capture for SAL canvas apps.
// Mobile Safari friendly: tracks active touch.identifier and maps client X/Y to canvas pixels.

export const KEY_LEFT = 1;
export const KEY_RIGHT = 2;
export const KEY_UP = 4;
export const KEY_DOWN = 8;
export const KEY_ACTION = 16;

const KEY_CODE_MAP = Object.freeze({
  ArrowLeft: KEY_LEFT, KeyA: KEY_LEFT,
  ArrowRight: KEY_RIGHT, KeyD: KEY_RIGHT,
  ArrowUp: KEY_UP, KeyW: KEY_UP,
  ArrowDown: KEY_DOWN, KeyS: KEY_DOWN,
  Space: KEY_ACTION, Enter: KEY_ACTION, KeyZ: KEY_ACTION, KeyJ: KEY_ACTION,
});

const SCROLL_KEY_CODES = new Set(["ArrowLeft", "ArrowRight", "ArrowUp", "ArrowDown", "Space"]);
const clampInt = (v, min, max) => Math.max(min, Math.min(max, Math.floor(v)));
const isEditable = (el) =>
  Boolean(el && (el.isContentEditable || /^(INPUT|TEXTAREA|SELECT)$/.test(el.tagName ?? "")));
const shouldIgnoreKey = (e) => e.metaKey || e.ctrlKey || e.altKey || isEditable(e.target);

export function bindSalInput({ canvas, width, height, preventKeyScroll = true, onUserGesture }) {
  const input = { pointerX: 0, pointerY: 0, pointerDown: 0, keysMask: 0, action: 0 };
  const pressedCodes = new Set();
  let activeTouchId = null, pointerActive = false;

  const mapPoint = (clientX, clientY) => {
    const rect = canvas.getBoundingClientRect();
    if (rect.width <= 0 || rect.height <= 0) return;
    input.pointerX = clampInt(((clientX - rect.left) * width) / rect.width, 0, width - 1);
    input.pointerY = clampInt(((clientY - rect.top) * height) / rect.height, 0, height - 1);
  };
  const findTouch = (list) => {
    for (let i = 0; i < list.length; i += 1) if (list[i].identifier === activeTouchId) return list[i];
    return null;
  };
  const recomputeKeysMask = () => {
    let mask = 0;
    for (const code of pressedCodes) mask |= KEY_CODE_MAP[code] ?? 0;
    input.keysMask = mask;
  };
  const resetAll = () => {
    activeTouchId = null; pointerActive = false; pressedCodes.clear();
    input.pointerDown = 0; input.keysMask = 0;
  };

  const onTouchStart = (e) => {
    if (e.cancelable) e.preventDefault();
    if (activeTouchId === null && e.changedTouches.length > 0) {
      const t = e.changedTouches[0];
      activeTouchId = t.identifier; pointerActive = false;
      mapPoint(t.clientX, t.clientY);
      input.pointerDown = 1; input.action |= 1;
    }
    onUserGesture?.();
  };
  const onTouchMove = (e) => {
    const t = activeTouchId !== null ? (findTouch(e.changedTouches) ?? findTouch(e.touches)) : null;
    if (!t) return;
    if (e.cancelable) e.preventDefault();
    mapPoint(t.clientX, t.clientY);
  };
  const onTouchEnd = (e) => {
    if (activeTouchId !== null && findTouch(e.changedTouches)) { activeTouchId = null; input.pointerDown = 0; }
  };
  const onPointerDown = (e) => {
    if (e.pointerType === "touch" || activeTouchId !== null) return;
    if (e.isPrimary === false || (e.pointerType === "mouse" && e.button !== 0)) return;
    pointerActive = true;
    mapPoint(e.clientX, e.clientY);
    input.pointerDown = 1; input.action |= 1;
    onUserGesture?.();
  };
  const onPointerMove = (e) => {
    if (e.pointerType !== "touch" && activeTouchId === null && (pointerActive || e.target === canvas)) {
      mapPoint(e.clientX, e.clientY);
    }
  };
  const onPointerUp = (e) => {
    if (e.pointerType !== "touch" && pointerActive) { pointerActive = false; input.pointerDown = 0; }
  };
  const onKeyDown = (e) => {
    if (shouldIgnoreKey(e)) return;
    const bit = KEY_CODE_MAP[e.code];
    if (!bit) return;
    if (preventKeyScroll && SCROLL_KEY_CODES.has(e.code)) e.preventDefault();
    if (bit === KEY_ACTION && (input.keysMask & bit) === 0) input.action |= 1;
    pressedCodes.add(e.code);
    recomputeKeysMask();
    onUserGesture?.();
  };
  const onKeyUp = (e) => {
    if (shouldIgnoreKey(e) || !KEY_CODE_MAP[e.code]) return;
    pressedCodes.delete(e.code);
    recomputeKeysMask();
  };
  const onVisibility = () => { if (document.hidden) resetAll(); };

  const listeners = [
    [canvas, "touchstart", onTouchStart, { passive: false }],
    [canvas, "pointerdown", onPointerDown],
    [window, "touchmove", onTouchMove, { passive: false }],
    [window, "touchend", onTouchEnd], [window, "touchcancel", onTouchEnd],
    [window, "pointermove", onPointerMove], [window, "pointerup", onPointerUp],
    [window, "pointercancel", onPointerUp], [window, "keydown", onKeyDown],
    [window, "keyup", onKeyUp], [window, "blur", resetAll],
    [document, "visibilitychange", onVisibility],
  ];
  for (const [t, ev, fn, opts] of listeners) t.addEventListener(ev, fn, opts);
  return {
    input,
    detach: () => { resetAll(); for (const [t, ev, fn] of listeners) t.removeEventListener(ev, fn); },
  };
}
