//! Validate foreign descriptors before crossing into the MVS body. SAL calls target
//! the body directly: they already obey MVS and may pass list-backed read views.

use super::{FnEmitter, by_pointer, callable_symbol, global, ret_sig_llvm};
use crate::llvm::{ret_llvm, scalar_param_llvm};
use sal_core::ast::ParamMode;
use sal_mir::mir::{MirFunction, MirType, TRAP_OVERFLOW};
use std::fmt::Write as _;

struct Span {
    base: String,
    end: String,
    nonempty: String,
    edit: bool,
}

impl FnEmitter<'_> {
    // @sace-calls checked_span
    // @sace-calls reject_overlap
    // @sace-calls finish_definition
    // @sace-calls fixed_span
    /// The checked public signature deliberately carries no pointer attributes. Only the
    /// successful edge calls the private implementation with its original attributes.
    pub(super) fn slice_entry(&mut self, f: &MirFunction, body: &str, checked: bool) -> String {
        let mut args = Vec::new();
        let mut spans = Vec::new();
        for (i, p) in f.params.iter().enumerate() {
            let addr = format!("%p{i}");
            if !by_pointer(p) {
                args.push(format!("{} {addr}", scalar_param_llvm(&p.ty)));
                continue;
            }
            args.push(format!("ptr {addr}"));
            if !checked { continue; }
            let edit = p.mode == ParamMode::Edit;
            let size = self.mir.size_of(&p.ty);
            if let MirType::Slice(elem) = &p.ty {
                // Validate the descriptor address before loading any of its words.
                spans.push(self.fixed_span(&addr, size, false));
                spans.push(self.checked_span(&addr, elem, edit));
            } else {
                spans.push(self.fixed_span(&addr, size, edit));
                if p.ty == MirType::StrSlice {
                    self.check_string(&addr);
                }
            }
        }
        if f.ret.is_aggregate() {
            args.push("ptr %sret".to_owned());
            if checked { spans.push(self.fixed_span("%sret", self.mir.size_of(&f.ret), true)); }
        }
        for (i, a) in spans.iter().enumerate() {
            for b in &spans[..i] {
                if a.edit || b.edit {
                    self.reject_overlap(a, b);
                }
            }
        }
        let args = args.join(", ");
        let ret = ret_sig_llvm(&f.ret, false);
        let result = self.assign(&format!("call {ret} {}({args})", global(body)));
        self.emit(&format!("ret {} {result}", ret_llvm(&f.ret, false)));
        let name = global(&callable_symbol(&f.name, false));
        let args = if checked { args } else {
            super::param_list(self.mir, &f.params, &f.ret, true, sal_mir::mir::body_slices_arrays(&f.body))
        };
        let mut out = format!("define {ret} {name}({args}) #0 {{\nentry:\n");
        self.finish_definition(&mut out);
        out
    }

    // @sace-calls ll_dbg_take_blocks
    /// Flush one definition, leaving a fresh entry block for the implementation.
    pub(super) fn finish_definition(&mut self, out: &mut String) {
        out.push_str(&self.allocas);
        out.push_str(&self.code);
        for (code, label) in std::mem::take(&mut self.trap_blocks) {
            let _ = writeln!(out, "{label}:\n  call void @.sal.trap(i32 {code}) cold noreturn\n  unreachable");
        }
        out.push_str(&self.ll_dbg_take_blocks());
        out.push_str("}\n");
        self.allocas.clear();
        self.code.clear();
        self.cur = "entry".to_owned();
    }

    fn check_string(&mut self, addr: &str) {
        let [_, start, len] = self.view_words(addr);
        let combined = self.assign(&format!("or i64 {start}, {len}"));
        let negative = self.assign(&format!("icmp slt i64 {combined}, 0"));
        self.trap_if(&negative, TRAP_OVERFLOW);
        crate::llvm::checked::checked_integer_op(self, "llvm.sadd.with.overflow.i64", "i64", &start, &len);
    }

    /// Foreign views forwarded to a trusted SAL callee must satisfy the same invariants.
    pub(in crate::llvm) fn check_view_arg(&mut self, addr: &str, ty: &MirType) {
        if self.slices.contains_key(addr) { return; }
        match ty {
            MirType::Slice(elem) => { self.checked_span(addr, elem, false); }
            MirType::StrSlice => self.check_string(addr),
            _ => {}
        }
    }

    // @sace-calls checked_arithmetic
    fn checked_span(&mut self, addr: &str, elem: &MirType, edit: bool) -> Span {
        let [base, len, list] = self.view_words(addr);
        // C callers never supply runtime list handles, even in mixed modules.
        let foreign_list = self.assign(&format!("icmp ne i64 {list}, 0"));
        self.trap_if(&foreign_list, TRAP_OVERFLOW);
        let stride = self.mir.size_of(elem);
        let limit = i64::MAX.unsigned_abs() / u64::from(stride.max(1));
        let invalid = self.assign(&format!("icmp ugt i64 {len}, {limit}"));
        self.trap_if(&invalid, TRAP_OVERFLOW);
        let nonempty = self.assign(&format!("icmp ne i64 {len}, 0"));
        let null = self.assign(&format!("icmp eq i64 {base}, 0"));
        let missing = self.assign(&format!("and i1 {nonempty}, {null}"));
        self.trap_if(&missing, TRAP_OVERFLOW);
        // Exactly the stride used by slice_elem_ptr, including aggregate padding.
        let bytes = self.assign(&format!("mul nsw i64 {len}, {stride}"));
        let end = crate::llvm::checked::checked_integer_op(self, "llvm.uadd.with.overflow.i64", "i64", &base, &bytes);
        Span { base, end, nonempty, edit }
    }

    fn reject_overlap(&mut self, a: &Span, b: &Span) {
        let both = self.assign(&format!("and i1 {}, {}", a.nonempty, b.nonempty));
        let left = self.assign(&format!("icmp ult i64 {}, {}", a.base, b.end));
        let right = self.assign(&format!("icmp ult i64 {}, {}", b.base, a.end));
        let intersect = self.assign(&format!("and i1 {left}, {right}"));
        let overlap = self.assign(&format!("and i1 {both}, {intersect}"));
        self.trap_if(&overlap, TRAP_OVERFLOW);
    }
    /// MIR gives every fixed ABI object a positive size, including empty arrays.
    fn fixed_span(&mut self, addr: &str, size: u32, edit: bool) -> Span {
        let base = self.assign(&format!("ptrtoint ptr {addr} to i64"));
        let null = self.assign(&format!("icmp eq i64 {base}, 0"));
        self.trap_if(&null, TRAP_OVERFLOW);
        let end = crate::llvm::checked::checked_integer_op(
            self, "llvm.uadd.with.overflow.i64", "i64", &base, &size.to_string(),
        );
        Span { base, end, nonempty: "true".to_owned(), edit }
    }
}
