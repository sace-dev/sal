// iOS Safari safe WebAudio host for SAL DSP synthesis functions.
// Sets navigator.audioSession.type = "playback" and primes output on first gesture.

const sanitizeSample = (s) => (Number.isFinite(s) ? (s > 1 ? 1 : s < -1 ? -1 : s) : 0);
const UNLOCK_EVENTS = ["pointerdown", "touchstart", "keydown"];

function configureIosAudioSession() {
  try { if (typeof navigator !== "undefined" && navigator.audioSession) navigator.audioSession.type = "playback"; }
  catch { /* Ignore when audioSession is unsupported or read-only. */ }
}

function playMonoPcm(ctx, gainNode, samples) {
  const buffer = ctx.createBuffer(1, samples.length, ctx.sampleRate);
  buffer.getChannelData(0).set(samples);
  const source = ctx.createBufferSource();
  source.buffer = buffer;
  source.connect(gainNode);
  source.start();
  return { source, frameCount: samples.length, durationSec: samples.length / ctx.sampleRate };
}

export function createSalAudio({
  sampleRate = 44100, renderSampleFn, sal, pcmFormat = "i16", maxGain = 0.85, autoUnlock = true,
} = {}) {
  let ctx = null, gainNode = null, unlocked = false, muted = false, closed = false;

  const ensureContext = () => {
    if (closed) return null;
    if (ctx && ctx.state !== "closed") return ctx;
    ctx = gainNode = null;
    unlocked = false;
    const AudioCtx = globalThis.AudioContext ?? globalThis.webkitAudioContext;
    if (!AudioCtx) return null;
    configureIosAudioSession();
    try { ctx = Number.isFinite(sampleRate) && sampleRate > 0 ? new AudioCtx({ sampleRate }) : new AudioCtx(); }
    catch { ctx = new AudioCtx(); }
    gainNode = ctx.createGain();
    gainNode.gain.value = muted ? 0 : maxGain;
    gainNode.connect(ctx.destination);
    return ctx;
  };

  const onUnlockGesture = () => { void unlock(); };
  const detachUnlock = () => {
    if (typeof window !== "undefined") for (const ev of UNLOCK_EVENTS) window.removeEventListener(ev, onUnlockGesture);
  };

  const unlock = async () => {
    const audio = ensureContext();
    if (!audio) return false;
    configureIosAudioSession();
    try {
      if (audio.state === "suspended") await audio.resume();
      if (closed || !gainNode || audio !== ctx || audio.state === "closed") return false;
      if (!unlocked) { playMonoPcm(audio, gainNode, new Float32Array(1)); unlocked = audio.state === "running"; }
      if (unlocked) detachUnlock();
    } catch { return false; }
    return unlocked;
  };

  if (autoUnlock && typeof window !== "undefined") {
    for (const ev of UNLOCK_EVENTS) window.addEventListener(ev, onUnlockGesture, { passive: true });
  }

  const playTrigger = (trigger, customRenderFn) => {
    if (closed || muted || !trigger) return null;
    const { patch = 0, freqHz = 440, gainQ10 = 1024, durationMs = 100 } = trigger;
    if (!(Number.isFinite(durationMs) && durationMs > 0 && Number.isFinite(gainQ10) && gainQ10 > 0)) return null;
    const audio = ensureContext();
    if (!audio) return null;
    if (audio.state === "suspended") void unlock();

    const candidate = customRenderFn ?? renderSampleFn;
    const fn = typeof candidate === "string" ? sal?.[candidate] : candidate;
    if (typeof fn !== "function") throw new Error("createSalAudio requires renderSampleFn");
    const sr = audio.sampleRate;
    const count = Math.max(1, Math.round((sr * durationMs) / 1000));
    const pcm = new Float32Array(count);
    const scale = pcmFormat === "f32" ? 1 : 1 / 32768;
    for (let i = 0; i < count; i += 1) pcm[i] = sanitizeSample(fn(i, sr, patch, freqHz, gainQ10) * scale);
    return playMonoPcm(audio, gainNode, pcm);
  };

  const playBuffer = (bytePtr, sampleCount, opts = {}) => {
    if (closed || muted || !(Number.isInteger(sampleCount) && sampleCount > 0)) return null;
    const audio = ensureContext();
    if (!audio) return null;
    const mem = opts.memory ?? sal?.memory;
    if (!mem?.buffer) throw new Error("playBuffer requires WASM linear memory");
    const fmt = opts.pcmFormat ?? pcmFormat;
    const elemBytes = fmt === "f32" || fmt === "i32" ? 4 : 2;
    if (
      !Number.isInteger(bytePtr) || bytePtr < 0 || bytePtr % elemBytes !== 0 ||
      bytePtr + sampleCount * elemBytes > mem.buffer.byteLength
    ) return null;
    if (audio.state === "suspended") void unlock();

    const View = fmt === "f32" ? Float32Array : fmt === "i32" ? Int32Array : Int16Array;
    const src = new View(mem.buffer, bytePtr, sampleCount);
    const scale = fmt === "f32" ? 1 : 1 / 32768;
    const pcm = new Float32Array(sampleCount);
    for (let i = 0; i < sampleCount; i += 1) pcm[i] = sanitizeSample(src[i] * scale);
    return playMonoPcm(audio, gainNode, pcm);
  };

  return {
    unlock, playTrigger, playBuffer, isUnlocked: () => unlocked, getContext: () => ctx,
    setMuted: (m) => { muted = Boolean(m); if (gainNode) gainNode.gain.value = muted ? 0 : maxGain; },
    close: async () => {
      if (closed) return;
      closed = true; detachUnlock();
      if (ctx) { await ctx.close(); ctx = gainNode = null; }
      unlocked = false;
    },
  };
}
