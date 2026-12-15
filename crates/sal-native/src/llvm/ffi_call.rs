//! SAL 1.1.4 Track D3: LLVM prototypes and calls of foreign `extern function`s, a mechanical
//! translation of the shared [`sal_mir::lower_abi::ffi`] plan (the C11 `--header` prints the
//! same prototypes from [`sal_mir::mir::ffi_abi`]). Every value the foreign code wrote back
//! (`sret` / `out` result, `edit` argument) runs its `ffi_value_checks` before SAL reads it.

use super::func::FnEmitter;
use super::{LlvmError, ModState, callable_symbol, global, param_list, ret_sig_llvm, scalar_param_llvm};
use sal_mir::lower_abi::{FfiArgStep, FfiCheck, FfiRetStep, ffi_call_plan, ffi_value_checks};
use sal_mir::mir::ffi_abi::{FfiStatus, is_foreign_extern};
use sal_mir::mir::{MirArg, MirExtern, MirModule, MirType, TRAP_BOUNDS, TRAP_CAST};

// @sace-calls ffi_call_plan
// @sace-calls is_foreign_extern
// @sace-calls is_ptr_len
/// Declare `ext` once: runtime externs keep the word ABI, foreign ones get the D3 C ABI.
pub(super) fn ll_declare_extern(mir: &MirModule, st: &mut ModState, ext: &MirExtern) {
    let symbol = callable_symbol(&ext.name, true);
    if !is_foreign_extern(&ext.name) {
        st.declare(&symbol, &ret_sig_llvm(&ext.ret, true), &param_list(mir, &ext.params, &ext.ret, false, false));
        return;
    }
    let plan = ffi_call_plan(mir, ext);
    let mut parts = Vec::with_capacity(plan.params.len() + 1);
    for step in &plan.params {
        match step {
            FfiArgStep::Scalar(ty) => parts.push(scalar_param_llvm(ty)),
            FfiArgStep::BoolToI64 => parts.push(scalar_param_llvm(&MirType::Bool)),
            view if view.is_ptr_len() => parts.extend(["ptr".to_string(), "i64".to_string()]),
            _ => parts.push("ptr".to_string()),
        }
    }
    let ret = match plan.ret {
        FfiRetStep::Void | FfiRetStep::FromSret => "void".to_string(),
        FfiRetStep::DirectScalar | FfiRetStep::CanonicalizeBool => ret_sig_llvm(&ext.ret, true),
        FfiRetStep::StatusOption(_) | FfiRetStep::StatusResult(_) => "i32".to_string(),
    };
    st.declare(&symbol, &ret, &parts.join(", "));
}

impl FnEmitter<'_> {
    // @sace-calls ffi_call_plan
    // @sace-calls is_ptr_len
    // @sace-calls ll_view_parts
    // @sace-calls ll_status_result
    // @sace-calls ll_ffi_validate
    /// Call the foreign extern `ext` (its aggregate result lands in `sret` or a temporary).
    pub(super) fn ll_ffi_call(&mut self, ext: &MirExtern, args: &[MirArg], sret: Option<&str>) -> Result<String, LlvmError> {
        let plan = ffi_call_plan(self.mir, ext);
        let mut vals = Vec::with_capacity(plan.params.len() + 1);
        let mut edits = Vec::new();
        for ((arg, p), step) in args.iter().zip(&ext.params).zip(&plan.params) {
            let addr = match arg {
                MirArg::Place(place) => self.place_addr(place)?.0,
                MirArg::Value(e) if p.ty.is_aggregate() => self.agg_ptr(e)?,
                MirArg::Value(e) => {
                    let v = self.scalar(e)?;
                    vals.push(format!("{} {v}", scalar_param_llvm(&p.ty)));
                    continue;
                }
            };
            if step.is_ptr_len() {
                let (ptr, len) = self.ll_view_parts(&addr, *step == FfiArgStep::StrSlicePtrLen);
                vals.extend([format!("ptr {ptr}"), format!("i64 {len}")]);
            } else {
                if *step == FfiArgStep::EditRecordPtr {
                    edits.push((addr.clone(), p.ty.clone()));
                }
                vals.push(format!("ptr {addr}"));
            }
        }
        let target = global(&callable_symbol(&ext.name, true));
        let call = |vals: &[String]| format!("{target}({})", vals.join(", "));
        let result = match &plan.ret {
            FfiRetStep::Void => {
                self.emit(&format!("call void {}", call(&vals)));
                "0".to_string()
            }
            FfiRetStep::DirectScalar => self.assign(&format!("call {} {}", ret_sig_llvm(&ext.ret, true), call(&vals))),
            FfiRetStep::CanonicalizeBool => {
                let raw = self.assign(&format!("call {} {}", ret_sig_llvm(&ext.ret, true), call(&vals)));
                // Foreign code may return any non-zero word for `true`: canonicalize to 0 / 1.
                let nz = self.assign(&format!("icmp ne i64 {raw}, 0"));
                self.assign(&format!("zext i1 {nz} to i64"))
            }
            FfiRetStep::FromSret => {
                let dst = sret.map_or_else(|| self.alloca(&ext.ret), str::to_string);
                vals.push(format!("ptr {dst}"));
                self.emit(&format!("call void {}", call(&vals)));
                self.ll_ffi_validate(&ext.ret, &dst);
                "0".to_string()
            }
            FfiRetStep::StatusOption(status) | FfiRetStep::StatusResult(status) => {
                let dst = sret.map_or_else(|| self.alloca(&ext.ret), str::to_string);
                self.ll_status_result(&ext.ret, status, &dst, &target, vals);
                "0".to_string()
            }
        };
        for (addr, ty) in &edits {
            self.ll_ffi_validate(ty, addr);
        }
        Ok(result)
    }

    // @sace-calls ffi_value_checks
    // @sace-calls ll_ffi_checks
    /// Trap (`TRAP_CAST`) unless the `ty` value foreign code wrote at `addr` is valid SAL data.
    fn ll_ffi_validate(&mut self, ty: &MirType, addr: &str) {
        let checks = ffi_value_checks(self.mir, ty);
        self.ll_ffi_checks(&checks, addr);
    }

    // @sace-calls ll_load_tag
    // @sace-calls trap_if
    // @sace-calls ll_byte_slot
    /// Emit `checks` against the value at `base` (array elements in a counted loop).
    fn ll_ffi_checks(&mut self, checks: &[FfiCheck], base: &str) {
        for check in checks {
            match check {
                FfiCheck::Tag { offset, ty, variants } => {
                    let at = self.gep(base, *offset);
                    let tag = self.ll_load_tag(ty, &at);
                    let bad = self.assign(&format!("icmp uge i64 {tag}, {variants}"));
                    self.trap_if(&bad, TRAP_CAST);
                }
                FfiCheck::Array { offset, len, stride, each } => {
                    let start = self.gep(base, *offset);
                    let counter = self.ll_byte_slot(8);
                    self.emit(&format!("store i64 0, ptr {counter}, align 8"));
                    let (head, body, done) = (self.label("ffi_chk_head"), self.label("ffi_chk_body"), self.label("ffi_chk_done"));
                    self.emit(&format!("br label %{head}"));
                    self.start_block(&head);
                    let i = self.assign(&format!("load i64, ptr {counter}, align 8"));
                    let more = self.assign(&format!("icmp ult i64 {i}, {len}"));
                    self.emit(&format!("br i1 {more}, label %{body}, label %{done}"));
                    self.start_block(&body);
                    let off = self.assign(&format!("mul i64 {i}, {stride}"));
                    let elem = self.assign(&format!("getelementptr inbounds i8, ptr {start}, i64 {off}"));
                    self.ll_ffi_checks(each, &elem);
                    let next = self.assign(&format!("add i64 {i}, 1"));
                    self.emit(&format!("store i64 {next}, ptr {counter}, align 8"));
                    self.emit(&format!("br label %{head}"));
                    self.start_block(&done);
                }
            }
        }
    }

    /// `(element pointer, length)` of the view stored at `addr` (a `StrSlice` if `str_view`).
    fn ll_view_parts(&mut self, addr: &str, str_view: bool) -> (String, String) {
        if str_view {
            let handle = self.assign(&format!("load i64, ptr {addr}, align 8"));
            let start_at = self.gep(addr, 8);
            let start = self.assign(&format!("load i64, ptr {start_at}, align 8"));
            let len_at = self.gep(addr, 16);
            let len = self.assign(&format!("load i64, ptr {len_at}, align 8"));
            let data = self.rt_call("i64", "sal_rt_str_data", &[("i64", handle)]);
            let base = self.assign(&format!("inttoptr i64 {data} to ptr"));
            let ptr = self.assign(&format!("getelementptr i8, ptr {base}, i64 {start}"));
            return (ptr, len);
        }
        let len_at = self.gep(addr, 8);
        let len = self.assign(&format!("load i64, ptr {len_at}, align 8"));
        let list_at = self.gep(addr, 16);
        let list = self.assign(&format!("load i64, ptr {list_at}, align 8"));
        let listed = self.assign(&format!("icmp ne i64 {list}, 0"));
        self.trap_if(&listed, TRAP_BOUNDS);
        let ptr = self.assign(&format!("load ptr, ptr {addr}, align 8"));
        (ptr, len)
    }

    // @sace-calls ll_store_tag
    // @sace-calls zero_into
    // @sace-calls narrow_i64
    // @sace-calls ll_ffi_validate
    /// Call through `T *out` into `dst`'s payload, then store the tag (and `Err` code) of the status.
    fn ll_status_result(&mut self, ret: &MirType, status: &FfiStatus, dst: &str, target: &str, mut vals: Vec<String>) {
        self.zero_into(dst, ret);
        let out = self.gep(dst, status.out.offset);
        vals.push(format!("ptr {out}"));
        let code = self.assign(&format!("call i32 {target}({})", vals.join(", ")));
        let ok = self.assign(&format!("icmp eq i32 {code}, 0"));
        let (ok_label, fail_label, join) = (self.label("ffi_ok"), self.label("ffi_fail"), self.label("ffi_join"));
        self.emit(&format!("br i1 {ok}, label %{ok_label}, label %{fail_label}"));
        self.start_block(&ok_label);
        self.ll_ffi_validate(&status.out.ty, &out);
        self.ll_store_tag(ret, status.ok_tag, dst);
        self.emit(&format!("br label %{join}"));
        self.start_block(&fail_label);
        // A failed call leaves no payload behind (`None` / `Err` compare and hash by tag first).
        self.zero_into(dst, ret);
        self.ll_store_tag(ret, status.fail_tag, dst);
        if let Some(field) = &status.code {
            let wide = self.assign(&format!("sext i32 {code} to i64"));
            let v = self.narrow_i64(&wide, &field.ty);
            let at = self.gep(dst, field.offset);
            self.store(&field.ty, &v, &at);
        }
        self.emit(&format!("br label %{join}"));
        self.start_block(&join);
    }
}
