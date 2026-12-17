//! Pure-Rust WebAssembly 1.0 binary format and instruction encoder.

/// WebAssembly 1.0 magic header (`\0asm`) + version 1 (`01 00 00 00`).
pub const WASM_HEADER: [u8; 8] = [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00];

/// Initial linear memory stack pointer: top of 1 page (64 KiB).
pub const STACK_INIT_BYTES: i32 = 65_536;

/// Global index of the mutable `$sp` stack pointer.
pub const SP_GLOBAL_IDX: u32 = 0;

/// Global index of the mutable `$top`: incoming `$sp` of the outermost live SAL frame (0 idle).
pub const TOP_GLOBAL_IDX: u32 = 1;

/// WebAssembly 1.0 value types used by SAL lowering.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ValType {
    I32,
    I64,
    F32,
    F64,
}

impl ValType {
    pub const fn byte(self) -> u8 {
        match self {
            Self::I32 => 0x7F,
            Self::I64 => 0x7E,
            Self::F32 => 0x7D,
            Self::F64 => 0x7C,
        }
    }
}

/// WebAssembly 1.0 function type signature (`func` = `0x60`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FuncType {
    pub params: Vec<ValType>,
    pub results: Vec<ValType>,
}

/// Deduplicate a [`FuncType`] into the module's Section 1 type table.
pub fn intern_func_type(types: &mut Vec<FuncType>, ft: FuncType) -> u32 {
    if let Some(pos) = types.iter().position(|existing| existing == &ft) {
        pos as u32
    } else {
        let next = types.len() as u32;
        types.push(ft);
        next
    }
}

/// WebAssembly 1.0 imported host function entry (Section 2).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ImportFunc {
    pub module: &'static str,
    pub name: String,
    pub type_idx: u32,
}

/// Deferred call target patched once the final import count is known.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CallTarget {
    Defined(u32),
    Import(String),
    Internal(&'static str),
}

/// Export descriptor kind byte.
#[derive(Debug, Clone, Copy)]
pub enum ExportKind {
    Func = 0x00,
    Memory = 0x02,
}

/// Encoded function body (local declarations + resolved instruction bytes).
#[derive(Debug, Clone)]
pub struct FuncBody {
    pub locals: Vec<(u32, ValType)>,
    pub code: Vec<u8>,
}

/// Unresolved function body before final import/defined function index patching.
#[derive(Debug)]
pub struct RawFuncBody {
    pub locals: Vec<(u32, ValType)>,
    pub code: CodeBuf,
}

/// Instruction byte buffer for a single WebAssembly function.
#[derive(Debug, Default)]
pub struct CodeBuf {
    bytes: Vec<u8>,
    calls: Vec<(usize, CallTarget)>,
    /// Number of currently open structured blocks (`block` / `loop` / `if`).
    depth: u32,
}

impl CodeBuf {
    pub fn new() -> Self {
        Self { bytes: Vec::new(), calls: Vec::new(), depth: 0 }
    }

    pub fn prepend(&mut self, mut prefix: Self) {
        let shift = prefix.bytes.len();
        prefix.bytes.extend_from_slice(&self.bytes);
        for (pos, target) in self.calls.drain(..) {
            prefix.calls.push((pos + shift, target));
        }
        prefix.depth = self.depth;
        *self = prefix;
    }

    pub fn resolve_calls<E>(
        &self,
        mut resolve: impl FnMut(&CallTarget) -> Result<u32, E>,
    ) -> Result<Vec<u8>, E> {
        let mut out = Vec::with_capacity(self.bytes.len() + self.calls.len() * 3);
        let mut cursor = 0usize;
        for (pos, target) in &self.calls {
            out.extend_from_slice(&self.bytes[cursor..*pos]);
            out.push(0x10);
            push_uleb32(&mut out, resolve(target)?);
            cursor = *pos;
        }
        out.extend_from_slice(&self.bytes[cursor..]);
        Ok(out)
    }

    pub fn op(&mut self, opcode: u8) { self.bytes.push(opcode); }
    pub fn unreachable(&mut self) { self.bytes.push(0x00); }
    pub fn block_void(&mut self) { self.depth += 1; self.bytes.push(0x02); self.bytes.push(0x40); }
    pub fn loop_void(&mut self) { self.depth += 1; self.bytes.push(0x03); self.bytes.push(0x40); }
    pub fn if_void(&mut self) { self.depth += 1; self.bytes.push(0x04); self.bytes.push(0x40); }
    pub fn if_i64(&mut self) { self.depth += 1; self.bytes.push(0x04); self.bytes.push(ValType::I64.byte()); }
    pub fn else_(&mut self) { self.bytes.push(0x05); }
    pub fn end(&mut self) { self.depth = self.depth.saturating_sub(1); self.bytes.push(0x0B); }
    /// Structured nesting depth; `br (depth - d)` targets the block opened at depth `d`.
    pub const fn depth(&self) -> u32 { self.depth }
    pub fn ret(&mut self) { self.bytes.push(0x0F); }
    pub fn drop_(&mut self) { self.bytes.push(0x1A); }

    pub fn br(&mut self, depth: u32) {
        self.bytes.push(0x0C);
        push_uleb32(&mut self.bytes, depth);
    }

    pub fn br_if(&mut self, depth: u32) {
        self.bytes.push(0x0D);
        push_uleb32(&mut self.bytes, depth);
    }

    pub fn call_defined(&mut self, defined_idx: u32) {
        self.calls.push((self.bytes.len(), CallTarget::Defined(defined_idx)));
    }

    pub fn call_import(&mut self, name: &str) {
        self.calls.push((self.bytes.len(), CallTarget::Import(name.to_string())));
    }

    pub fn local_get(&mut self, idx: u32) {
        self.bytes.push(0x20);
        push_uleb32(&mut self.bytes, idx);
    }

    pub fn local_set(&mut self, idx: u32) {
        self.bytes.push(0x21);
        push_uleb32(&mut self.bytes, idx);
    }

    pub fn global_get(&mut self, idx: u32) {
        self.bytes.push(0x23);
        push_uleb32(&mut self.bytes, idx);
    }

    pub fn global_set(&mut self, idx: u32) {
        self.bytes.push(0x24);
        push_uleb32(&mut self.bytes, idx);
    }

    pub fn load_val(&mut self, ty: ValType, offset: u32) {
        let (opcode, align) = match ty {
            ValType::I32 => (0x28, 2),
            ValType::I64 => (0x29, 3),
            ValType::F32 => (0x2A, 2),
            ValType::F64 => (0x2B, 3),
        };
        self.bytes.push(opcode);
        push_uleb32(&mut self.bytes, align);
        push_uleb32(&mut self.bytes, offset);
    }

    pub fn store_val(&mut self, ty: ValType, offset: u32) {
        let (opcode, align) = match ty {
            ValType::I32 => (0x36, 2),
            ValType::I64 => (0x37, 3),
            ValType::F32 => (0x38, 2),
            ValType::F64 => (0x39, 3),
        };
        self.bytes.push(opcode);
        push_uleb32(&mut self.bytes, align);
        push_uleb32(&mut self.bytes, offset);
    }

    /// Load a `bytes`-wide (1 / 2 / 4) unsigned integer at `offset`, zero-extended to `ty`; a
    /// full-width access (or a float) is a plain [`Self::load_val`].
    pub fn wasm_load_mem(&mut self, ty: ValType, bytes: u32, offset: u32) {
        let (opcode, align) = match (ty, bytes) {
            (ValType::I64, 1) => (0x31, 0),
            (ValType::I64, 2) => (0x33, 1),
            (ValType::I64, 4) => (0x35, 2),
            (ValType::I32, 1) => (0x2D, 0),
            (ValType::I32, 2) => (0x2F, 1),
            _ => return self.load_val(ty, offset),
        };
        self.bytes.push(opcode);
        push_uleb32(&mut self.bytes, align);
        push_uleb32(&mut self.bytes, offset);
    }

    /// Load a `bytes`-wide (1 / 2) signed integer at `offset`, sign-extended to an `i32`
    /// (`i32.load8_s` / `i32.load16_s`); any other width is a plain `i32.load`.
    pub fn wasm_load_sext(&mut self, bytes: u32, offset: u32) {
        let (opcode, align) = match bytes {
            1 => (0x2C, 0),
            2 => (0x2E, 1),
            _ => return self.load_val(ValType::I32, offset),
        };
        self.bytes.push(opcode);
        push_uleb32(&mut self.bytes, align);
        push_uleb32(&mut self.bytes, offset);
    }

    /// Store the low `bytes` (1 / 2 / 4) of the `ty` value at `offset`; a full-width access (or
    /// a float) is a plain [`Self::store_val`].
    pub fn wasm_store_mem(&mut self, ty: ValType, bytes: u32, offset: u32) {
        let (opcode, align) = match (ty, bytes) {
            (ValType::I64, 1) => (0x3C, 0),
            (ValType::I64, 2) => (0x3D, 1),
            (ValType::I64, 4) => (0x3E, 2),
            (ValType::I32, 1) => (0x3A, 0),
            (ValType::I32, 2) => (0x3B, 1),
            _ => return self.store_val(ty, offset),
        };
        self.bytes.push(opcode);
        push_uleb32(&mut self.bytes, align);
        push_uleb32(&mut self.bytes, offset);
    }

    pub fn i32_const(&mut self, val: i32) {
        self.bytes.push(0x41);
        push_sleb32(&mut self.bytes, val);
    }

    pub fn i64_const(&mut self, val: i64) {
        self.bytes.push(0x42);
        push_sleb64(&mut self.bytes, val);
    }

    pub fn f32_const(&mut self, val: f32) {
        self.bytes.push(0x43);
        self.bytes.extend_from_slice(&val.to_le_bytes());
    }

    pub fn f64_const(&mut self, val: f64) {
        self.bytes.push(0x44);
        self.bytes.extend_from_slice(&val.to_le_bytes());
    }
    pub fn call_internal(&mut self, name: &'static str) {
        self.calls.push((self.bytes.len(), CallTarget::Internal(name)));
    }
    pub fn internal_calls(&self) -> impl Iterator<Item = &'static str> + '_ {
        self.calls.iter().filter_map(|(_, target)| match *target {
            CallTarget::Internal(name) => Some(name),
            CallTarget::Defined(_) | CallTarget::Import(_) => None,
        })
    }
}

fn push_section(out: &mut Vec<u8>, id: u8, payload: &[u8]) {
    out.push(id);
    push_uleb32(out, payload.len() as u32);
    out.extend_from_slice(payload);
}

fn push_name(out: &mut Vec<u8>, s: &str) {
    let bytes = s.as_bytes();
    push_uleb32(out, bytes.len() as u32);
    out.extend_from_slice(bytes);
}

fn push_uleb32(out: &mut Vec<u8>, mut val: u32) {
    loop {
        let mut byte = (val & 0x7F) as u8;
        val >>= 7;
        if val != 0 {
            byte |= 0x80;
        }
        out.push(byte);
        if val == 0 {
            break;
        }
    }
}

fn push_sleb32(out: &mut Vec<u8>, mut val: i32) {
    loop {
        let byte = (val & 0x7F) as u8;
        val >>= 7;
        let done = (val == 0 && (byte & 0x40) == 0) || (val == -1 && (byte & 0x40) != 0);
        out.push(if done { byte } else { byte | 0x80 });
        if done {
            break;
        }
    }
}

fn push_sleb64(out: &mut Vec<u8>, mut val: i64) {
    loop {
        let byte = (val & 0x7F) as u8;
        val >>= 7;
        let done = (val == 0 && (byte & 0x40) == 0) || (val == -1 && (byte & 0x40) != 0);
        out.push(if done { byte } else { byte | 0x80 });
        if done {
            break;
        }
    }
}

/// Assemble a complete WebAssembly 1.0 module binary.
#[allow(clippy::too_many_arguments)]
pub fn encode_wasm_module(
    types: &[FuncType],
    imports: &[ImportFunc],
    func_type_indices: &[u32],
    exports: &[(&str, ExportKind, u32)],
    bodies: &[FuncBody],
    rodata: &[u8],
    mem_pages: u32,
    stack_bytes: u32,
    heap_globals: &[(ValType, i64)],
) -> Vec<u8> {
    let code_est: usize = bodies.iter().map(|b| b.code.len() + b.locals.len() * 3 + 8).sum();
    let export_est: usize = exports.iter().map(|(n, _, _)| n.len() + 6).sum();
    let mut out = Vec::with_capacity(256 + code_est + export_est + rodata.len() + func_type_indices.len() * 2);
    out.extend_from_slice(&WASM_HEADER);
    // Section 1: Type section
    let mut sec = Vec::new();
    push_uleb32(&mut sec, types.len() as u32);
    for ft in types {
        sec.push(0x60);
        push_uleb32(&mut sec, ft.params.len() as u32);
        for p in &ft.params {
            sec.push(p.byte());
        }
        push_uleb32(&mut sec, ft.results.len() as u32);
        for r in &ft.results {
            sec.push(r.byte());
        }
    }
    push_section(&mut out, 1, &sec);
    // Section 2: Import section (only emitted when needed)
    if !imports.is_empty() {
        sec.clear();
        push_uleb32(&mut sec, imports.len() as u32);
        for imp in imports {
            push_name(&mut sec, imp.module);
            push_name(&mut sec, &imp.name);
            sec.push(0x00);
            push_uleb32(&mut sec, imp.type_idx);
        }
        push_section(&mut out, 2, &sec);
    }
    // Section 3: Function section
    sec.clear();
    push_uleb32(&mut sec, func_type_indices.len() as u32);
    for &idx in func_type_indices {
        push_uleb32(&mut sec, idx);
    }
    push_section(&mut out, 3, &sec);
    // Section 5: Memory section (`mem_pages` * 64 KiB: shadow stack + static `rodata`)
    sec.clear();
    push_uleb32(&mut sec, 1);
    sec.push(0x00);
    push_uleb32(&mut sec, mem_pages);
    push_section(&mut out, 5, &sec);
    // Section 6: Global section (mutable i32 $sp = stack_bytes, mutable i32 $top = 0, then the
    // lazily emitted heap globals, if any)
    let stack_init = stack_bytes.cast_signed();
    sec.clear();
    push_uleb32(&mut sec, u32::try_from(2 + heap_globals.len()).unwrap_or(u32::MAX));
    for &(ty, init) in [(ValType::I32, i64::from(stack_init)), (ValType::I32, 0)].iter().chain(heap_globals) {
        sec.extend_from_slice(&[ty.byte(), 0x01, if ty == ValType::I64 { 0x42 } else { 0x41 }]);
        push_sleb64(&mut sec, if ty == ValType::I64 { init } else { i64::from(i32::try_from(init).unwrap_or(i32::MAX)) });
        sec.push(0x0B);
    }
    push_section(&mut out, 6, &sec);
    // Section 7: Export section
    sec.clear();
    push_uleb32(&mut sec, exports.len() as u32);
    for &(name, kind, idx) in exports {
        push_name(&mut sec, name);
        sec.push(kind as u8);
        push_uleb32(&mut sec, idx);
    }
    push_section(&mut out, 7, &sec);
    // Section 10: Code section
    sec.clear();
    push_uleb32(&mut sec, bodies.len() as u32);
    let mut body_buf = Vec::new();
    for body in bodies {
        body_buf.clear();
        push_uleb32(&mut body_buf, body.locals.len() as u32);
        for &(count, ty) in &body.locals {
            push_uleb32(&mut body_buf, count);
            body_buf.push(ty.byte());
        }
        body_buf.extend_from_slice(&body.code);
        body_buf.push(0x0B);
        push_uleb32(&mut sec, body_buf.len() as u32);
        sec.extend_from_slice(&body_buf);
    }
    push_section(&mut out, 10, &sec);
    // Section 11: Active data segment at `stack_bytes` (only emitted when non-empty)
    if !rodata.is_empty() {
        sec.clear();
        push_uleb32(&mut sec, 1);
        push_uleb32(&mut sec, 0);
        sec.push(0x41);
        push_sleb32(&mut sec, stack_init);
        sec.push(0x0B);
        push_uleb32(&mut sec, u32::try_from(rodata.len()).unwrap_or(u32::MAX));
        sec.extend_from_slice(rodata);
        push_section(&mut out, 11, &sec);
    }
    out
}
