// sal-gpu points mode: persistence-fade trails for the WebGL and WebGPU renderers. Zero deps, ES2022.
// Each frame first multiplies the accumulated image by `fade` (blend-constant pass, no readback),
// then the renderer adds the point sprites on top (additive blending) -> smooth comet trails.

const FADE_VS = "attribute vec2 a_pos;void main(){gl_Position=vec4(a_pos,0.0,1.0);}";
const FADE_FS = "precision mediump float;void main(){gl_FragColor=vec4(0.0);}";

/** WebGL trails on a `preserveDrawingBuffer` canvas: `fade(f)` scales the kept image by `f`. */
export function createGlTrails(gl, compileProgram) {
  const prog = compileProgram(gl, FADE_VS, FADE_FS);
  const buf = gl.createBuffer();
  gl.bindBuffer(gl.ARRAY_BUFFER, buf);
  gl.bufferData(gl.ARRAY_BUFFER, new Float32Array([-1, -1, 3, -1, -1, 3]), gl.STATIC_DRAW);
  const aPos = gl.getAttribLocation(prog, "a_pos");
  return {
    fade(f) {
      const k = Number.isFinite(f) ? Math.min(1, Math.max(0, f)) : 0.9;
      gl.useProgram(prog);
      gl.bindBuffer(gl.ARRAY_BUFFER, buf);
      gl.enableVertexAttribArray(aPos);
      gl.vertexAttribPointer(aPos, 2, gl.FLOAT, false, 0, 0);
      gl.enable(gl.BLEND);
      gl.blendColor(0, 0, 0, k);
      gl.blendFunc(gl.ZERO, gl.CONSTANT_ALPHA);
      gl.drawArrays(gl.TRIANGLES, 0, 3);
      gl.disable(gl.BLEND);
      gl.disableVertexAttribArray(aPos);
    },
    dispose() { gl.deleteProgram(prog); gl.deleteBuffer(buf); },
  };
}

const TRI = "@vertex fn vs(@builtin(vertex_index) i: u32) -> VO { var o: VO; let p = vec2f(f32((i << 1u) & 2u), f32(i & 2u));"
  + " o.pos = vec4f(p * 2.0 - 1.0, 0.0, 1.0); o.uv = vec2f(p.x, 1.0 - p.y); return o; }";
const BLIT_WGSL = "struct VO { @builtin(position) pos: vec4f, @location(0) uv: vec2f };" + TRI
  + "@group(0) @binding(0) var t: texture_2d<f32>; @group(0) @binding(1) var s: sampler;"
  + "@fragment fn fade() -> @location(0) vec4f { return vec4f(0.0); }"
  + "@fragment fn blit(v: VO) -> @location(0) vec4f { return textureSample(t, s, v.uv); }";
const TEX_USAGE = 0x10 | 0x04; // RENDER_ATTACHMENT | TEXTURE_BINDING

/**
 * WebGPU trails: points render into an offscreen accumulation texture (`view`), faded by `fade`
 * each frame, then blitted to the canvas. `begin(enc, f)` -> render pass on the accumulation
 * texture (fade already drawn); `end(enc, canvasView)` blits it.
 */
export function createGpuTrails(device, format) {
  const module = device.createShaderModule({ code: BLIT_WGSL });
  const target = (blend) => ({ module, entryPoint: blend ? "fade" : "blit", targets: [blend ? { format, blend } : { format }] });
  const fadeBlend = { color: { srcFactor: "zero", dstFactor: "constant", operation: "add" }, alpha: { srcFactor: "zero", dstFactor: "constant", operation: "add" } };
  const fadePipe = device.createRenderPipeline({ layout: "auto", vertex: { module, entryPoint: "vs" }, fragment: target(fadeBlend), primitive: { topology: "triangle-list" } });
  const blitPipe = device.createRenderPipeline({ layout: "auto", vertex: { module, entryPoint: "vs" }, fragment: target(null), primitive: { topology: "triangle-list" } });
  const sampler = device.createSampler({ magFilter: "linear", minFilter: "linear" });
  const k = [0, 0, 0, 0];
  let tex = null, view = null, group = null, w = 0, h = 0;
  const ensure = (nw, nh) => {
    if (tex && nw === w && nh === h) return;
    tex?.destroy?.();
    w = nw; h = nh;
    tex = device.createTexture({ size: [w, h], format, usage: TEX_USAGE });
    view = tex.createView();
    group = device.createBindGroup({ layout: blitPipe.getBindGroupLayout(0), entries: [{ binding: 0, resource: view }, { binding: 1, resource: sampler }] });
  };
  return {
    begin(enc, f, nw, nh) {
      const fresh = !tex || nw !== w || nh !== h;
      ensure(nw, nh);
      const pass = enc.beginRenderPass({ colorAttachments: [{ view, loadOp: fresh ? "clear" : "load", storeOp: "store", clearValue: { r: 0, g: 0, b: 0, a: 1 } }] });
      k[0] = k[1] = k[2] = k[3] = Number.isFinite(f) ? Math.min(1, Math.max(0, f)) : 0.9;
      pass.setPipeline(fadePipe);
      pass.setBlendConstant(k);
      pass.draw(3);
      return pass;
    },
    end(enc, canvasView) {
      const pass = enc.beginRenderPass({ colorAttachments: [{ view: canvasView, loadOp: "clear", storeOp: "store", clearValue: { r: 0, g: 0, b: 0, a: 1 } }] });
      pass.setPipeline(blitPipe);
      pass.setBindGroup(0, group);
      pass.draw(3);
      pass.end();
    },
    dispose() { tex?.destroy?.(); tex = null; },
  };
}
