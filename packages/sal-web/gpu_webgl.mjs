// sal-gpu WebGL2 / WebGL1 fallback renderer for `./shaders/<shader>.glsl`. Zero deps, ES2022.
// Uniforms: `vec4 u_meta` (time, aspect, mx, my), `vec4 u_ctrl` (down, preset, flags, dpr),
// `vec4 u_params[16]`, optional `sampler2D sal_tex`. Fragment mode: the file is a fragment shader
// (host full-screen triangle, `varying`/`in vec2 v_uv`). Points mode: vertex + fragment split by a
// `#pragma sal-fragment` line; attribute `vec4 a_vert` per point, additive blending, fade trails.
import { createGlTrails } from "./gpu_points.mjs";

const SPLIT_RE = /^[ \t]*#pragma sal-fragment[ \t]*$/m;
const VS1 = "attribute vec2 a_pos;varying vec2 v_uv;void main(){v_uv=a_pos*0.5+0.5;gl_Position=vec4(a_pos,0.0,1.0);}";
const VS3 = "#version 300 es\nin vec2 a_pos;out vec2 v_uv;void main(){v_uv=a_pos*0.5+0.5;gl_Position=vec4(a_pos,0.0,1.0);}";

/** `.glsl` source -> `{ vs, fs }` (points need both halves; fragment mode adds the host vertex shader). */
export function splitGlsl(src, mode) {
  const m = SPLIT_RE.exec(src);
  if (m) return { vs: src.slice(0, m.index).trim(), fs: src.slice(m.index + m[0].length).trim() };
  if (mode === "points") throw new Error("sal-gpu: points .glsl needs a `#pragma sal-fragment` split");
  const fs = src.trim();
  return { vs: fs.startsWith("#version 300 es") ? VS3 : VS1, fs };
}

export function compileProgram(gl, vsSrc, fsSrc) {
  const shader = (type, src) => {
    const s = gl.createShader(type);
    gl.shaderSource(s, src);
    gl.compileShader(s);
    if (!gl.getShaderParameter(s, gl.COMPILE_STATUS)) throw new Error(`sal-gpu: GLSL compile failed: ${gl.getShaderInfoLog(s)}`);
    return s;
  };
  const vs = shader(gl.VERTEX_SHADER, vsSrc), fs = shader(gl.FRAGMENT_SHADER, fsSrc), prog = gl.createProgram();
  gl.attachShader(prog, vs); gl.attachShader(prog, fs);
  gl.linkProgram(prog);
  gl.deleteShader(vs); gl.deleteShader(fs);
  if (!gl.getProgramParameter(prog, gl.LINK_STATUS)) throw new Error(`sal-gpu: GLSL link failed: ${gl.getProgramInfoLog(prog)}`);
  return prog;
}

/** `createWebGl(canvas, src, sim, uni)` -> renderer `{ backend, frame(w, h), dispose() }` or null (no context). */
export function createWebGl(canvas, src, sim, uni) {
  const props = sim.props, points = props.mode === "points";
  const attrs = { alpha: false, antialias: false, premultipliedAlpha: false, preserveDrawingBuffer: points, powerPreference: "high-performance" };
  let backend = "webgl2", gl = canvas.getContext("webgl2", attrs);
  if (!gl) { backend = "webgl"; gl = canvas.getContext("webgl", attrs) ?? canvas.getContext("experimental-webgl", attrs); }
  if (!gl) return null;
  const { vs, fs } = splitGlsl(src, props.mode);
  const prog = compileProgram(gl, vs, fs);
  const loc = (n) => gl.getUniformLocation(prog, n);
  const uMeta = loc("u_meta"), uCtrl = loc("u_ctrl"), uParams = loc("u_params[0]") ?? loc("u_params"), uTex = loc("sal_tex");
  const metaV = uni.subarray(0, 4), ctrlV = uni.subarray(4, 8), paramsV = uni.subarray(8, 72);
  const buf = gl.createBuffer();
  gl.bindBuffer(gl.ARRAY_BUFFER, buf);
  const vertsCount = Number(props.vertsCount) | 0;
  if (points) gl.bufferData(gl.ARRAY_BUFFER, vertsCount * 16, gl.DYNAMIC_DRAW);
  else gl.bufferData(gl.ARRAY_BUFFER, new Float32Array([-1, -1, 3, -1, -1, 3]), gl.STATIC_DRAW);
  const aLoc = gl.getAttribLocation(prog, points ? "a_vert" : "a_pos");
  const tw = Number(props.texW) | 0, th = Number(props.texH) | 0;
  let tex = null;
  if (tw > 0 && th > 0) {
    tex = gl.createTexture();
    gl.bindTexture(gl.TEXTURE_2D, tex);
    for (const [k, v] of [[gl.TEXTURE_MIN_FILTER, gl.LINEAR], [gl.TEXTURE_MAG_FILTER, gl.LINEAR], [gl.TEXTURE_WRAP_S, gl.CLAMP_TO_EDGE], [gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE]]) gl.texParameteri(gl.TEXTURE_2D, k, v);
    gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA, tw, th, 0, gl.RGBA, gl.UNSIGNED_BYTE, null);
  }
  const trails = points ? createGlTrails(gl, compileProgram) : null;

  return {
    backend, gl,
    frame(w, h) {
      gl.viewport(0, 0, w, h);
      if (trails) trails.fade(Number(sim.props.fade));
      gl.useProgram(prog);
      gl.uniform4fv(uMeta, metaV); gl.uniform4fv(uCtrl, ctrlV); gl.uniform4fv(uParams, paramsV);
      if (tex) {
        gl.activeTexture(gl.TEXTURE0);
        gl.bindTexture(gl.TEXTURE_2D, tex);
        const data = sim.tex;
        if (data) gl.texSubImage2D(gl.TEXTURE_2D, 0, 0, 0, tw, th, gl.RGBA, gl.UNSIGNED_BYTE, data);
        gl.uniform1i(uTex, 0);
      }
      gl.bindBuffer(gl.ARRAY_BUFFER, buf);
      if (points) {
        const verts = sim.verts;
        if (verts) gl.bufferSubData(gl.ARRAY_BUFFER, 0, verts);
      }
      if (aLoc >= 0) {
        gl.enableVertexAttribArray(aLoc);
        gl.vertexAttribPointer(aLoc, points ? 4 : 2, gl.FLOAT, false, 0, 0);
      }
      if (points) {
        gl.enable(gl.BLEND);
        gl.blendFunc(gl.ONE, gl.ONE);
        gl.drawArrays(gl.POINTS, 0, vertsCount);
        gl.disable(gl.BLEND);
      } else gl.drawArrays(gl.TRIANGLES, 0, 3);
    },
    dispose() {
      trails?.dispose();
      gl.deleteProgram(prog); gl.deleteBuffer(buf);
      if (tex) gl.deleteTexture(tex);
      gl.getExtension?.("WEBGL_lose_context")?.loseContext?.();
    },
  };
}
