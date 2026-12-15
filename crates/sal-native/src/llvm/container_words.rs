//! `SAL-7` multi-word container slots in LLVM IR: a mechanical translation of the shared
//! [`sal_mir::lower_abi::words`] plan (locked contract: `docs/design/SAL_1_1_4_CONTAINERS.md`).
//!
//! A `MirExprKind::Runtime` container op with a [`WordsOpPlan`] calls its `*_words` twin: staged
//! values go through 8-aligned `words * 8`-byte stack buffers (zeroed, then packed by the plan's
//! [`PackPlan`]), `ChildKind` tables are a constant global or a zeroed stack table filled by the
//! plan's [`KindWalk`] (`null` without handles), and reads unpack their out buffer per
//! [`ReadPlan`]. Ops without a plan (`Word64` slots) emit nothing here, so the single-word IR is
//! unchanged byte for byte.

use super::func::FnEmitter;
use super::{LlvmError, scalar_llvm};
use sal_core::numeric::IntWidth;
use sal_mir::lower_abi::{ChildKindPlan, KindStep, KindWalk, PackPlan, PackStep, ReadPlan, StagePlan, Unpack, WordsArg, WordsNew, WordsOpPlan, WordsRet, words_op_plan};
use sal_mir::mir::{MirExpr, MirExprKind, MirType, ScalarRepr};

const I64: MirType = MirType::Int(IntWidth::Int64);

/// `word + k` as an `i64` operand text (folded when `word` is a constant).
fn ll_word_plus(e: &mut FnEmitter<'_>, word: &str, k: u32) -> String {
    match word.parse::<i64>() {
        Ok(w) => (w + i64::from(k)).to_string(),
        Err(_) if k == 0 => word.to_string(),
        Err(_) => e.assign(&format!("add nuw nsw i64 {word}, {k}")),
    }
}

impl FnEmitter<'_> {
    // @sace-calls words_op_plan
    // @sace-calls lead
    // @sace-calls ll_words_stage
    // @sace-calls ll_words_read
    /// Emit `e` through its `*_words` twin when it has a [`WordsOpPlan`]: `Some(scalar result)`
    /// (`"0"` for an aggregate result, which is unpacked into `dst`), or `None` with nothing
    /// emitted (single-word path).
    pub(super) fn words_runtime(&mut self, e: &MirExpr, dst: Option<&str>) -> Result<Option<String>, LlvmError> {
        let MirExprKind::Runtime { symbol, args, check_error } = &e.kind else { return Ok(None) };
        let tys: Vec<&MirType> = args.iter().map(|a| &a.ty).collect();
        let Some(WordsOpPlan { target, new, args: steps, ret }) = words_op_plan(self.mir, symbol, &tys, &e.ty) else { return Ok(None) };
        let mut vals: Vec<(&str, String)> = new.iter().flat_map(WordsNew::lead).map(|w| ("i64", w.to_string())).collect();
        for (a, step) in args.iter().zip(&steps) {
            match step {
                WordsArg::Stage { plan, pass_kinds } => {
                    let (src, kinds) = self.ll_words_stage(a, plan)?;
                    vals.push(("ptr", src));
                    if *pass_kinds {
                        vals.push(("ptr", kinds));
                    }
                }
                WordsArg::Word => {
                    let v = self.scalar(a)?;
                    vals.push(("i64", self.widen_i64(&v, &a.ty)));
                }
            }
        }
        let WordsRet::Read(read) = ret else {
            let raw = self.rt_call("i64", &target, &vals);
            if *check_error {
                self.check_rt_error();
            }
            return Ok(Some(self.narrow_i64(&raw, &e.ty)));
        };
        Ok(Some(self.ll_words_read(e, &target, vals, read, *check_error, dst)))
    }

    // @sace-calls words_op_plan
    // @sace-calls ll_words_read
    /// Read element `k` of the `List<e.ty>` handle `list` through its `*_words` reader into a
    /// fresh slot (returned), or `None` for a `Word64` element (read with `sal_rt_list_get`).
    pub(super) fn ll_list_words_get(&mut self, e: &MirExpr, list: &str, k: &str) -> Option<String> {
        let list_ty = MirType::Container("List".to_string(), vec![e.ty.clone()]);
        let WordsOpPlan { target, ret: WordsRet::Read(read), .. } = words_op_plan(self.mir, "sal_rt_list_get", &[&list_ty, &I64], &e.ty)? else { return None };
        let slot = self.alloca(&e.ty);
        let v = self.ll_words_read(e, &target, vec![("i64", list.to_string()), ("i64", k.to_string())], read, true, Some(&slot));
        if !e.ty.is_aggregate() {
            self.store(&e.ty, &v, &slot);
        }
        Some(slot)
    }

    // @sace-calls ll_memcpy_bytes
    // @sace-calls normalize_options
    /// Call reader `target` with the `read` out buffer appended to `vals` and unpack exactly
    /// `byte_size` bytes of it (into `dst` for an aggregate `e`, else as a scalar).
    fn ll_words_read(&mut self, e: &MirExpr, target: &str, mut vals: Vec<(&str, String)>, read: ReadPlan, check: bool, dst: Option<&str>) -> String {
        // An in-place aggregate is written straight into `dst` (the runtime leaves `out`
        // untouched on a trap, which then never returns here).
        let direct = dst.filter(|_| read.unpack == Unpack::Aggregate { in_place: true });
        let buf = direct.map_or_else(|| self.ll_byte_slot(read.words * 8), str::to_string);
        vals.push(("ptr", buf.clone()));
        self.rt_call("i64", target, &vals);
        if check {
            self.check_rt_error();
        }
        match read.unpack {
            Unpack::Aggregate { .. } => {
                if let Some(d) = dst {
                    if direct.is_none() {
                        self.ll_memcpy_bytes(d, &buf, read.byte_size, read.byte_align);
                    }
                    // Canonical words carry zeroed inactive lanes; normalizing keeps the option
                    // invariant even against a foreign runtime.
                    self.normalize_options(d, &e.ty);
                }
                "0".to_string()
            }
            Unpack::Scalar => self.load(&e.ty, &buf),
            Unpack::Word => {
                let w = self.load(&I64, &buf);
                self.narrow_i64(&w, &e.ty)
            }
        }
    }

    // @sace-calls ll_zero_bytes
    // @sace-calls ll_words_pack
    // @sace-calls ll_words_kinds
    /// Evaluate `value` into a fresh zeroed staging buffer per `plan` (a `Word64` slot is one
    /// extended word) and return `(buffer, kinds operand)`.
    fn ll_words_stage(&mut self, value: &MirExpr, plan: &StagePlan) -> Result<(String, String), LlvmError> {
        let StagePlan::Inline { words, pack, kinds } = plan else {
            let v = self.scalar(value)?;
            let w = self.widen_i64(&v, &value.ty);
            let buf = self.ll_byte_slot(8);
            self.store(&I64, &w, &buf);
            return Ok((buf, "null".to_string()));
        };
        // Evaluate first: the value may branch or trap before the buffer is filled.
        let staged = if pack.is_some() { self.agg_ptr(value)? } else { self.scalar(value)? };
        let buf = self.ll_byte_slot(words * 8);
        self.ll_zero_bytes(&buf, words * 8, 8);
        match pack {
            Some(p) => self.ll_words_pack(p, &staged, &buf),
            None => self.store(&value.ty, &staged, &buf),
        }
        let kinds = self.ll_words_kinds(kinds, &buf, *words);
        Ok((buf, kinds))
    }

    // @sace-calls ll_memcpy_bytes
    // @sace-calls ll_pack_steps
    // @sace-calls counted_loop
    // @sace-calls ll_words_pack_choice
    // @sace-calls copy_value
    /// Copy the value at `src` into the zeroed image at `dst` as `plan` says.
    fn ll_words_pack(&mut self, plan: &PackPlan, src: &str, dst: &str) {
        match plan {
            PackPlan::Memcpy { bytes, align } => self.ll_memcpy_bytes(dst, src, *bytes, *align),
            PackPlan::Fields(steps) => self.ll_pack_steps(steps, src, dst),
            PackPlan::Array { len, stride, elem } => self.counted_loop(&len.to_string(), |e, i| {
                let s = e.assign(&format!("getelementptr inbounds [{stride} x i8], ptr {src}, i64 {i}"));
                let d = e.assign(&format!("getelementptr inbounds [{stride} x i8], ptr {dst}, i64 {i}"));
                e.ll_words_pack(elem, &s, &d);
            }),
            PackPlan::Choice { tag, variants, .. } => self.ll_words_pack_choice(*tag, variants, src, dst),
            PackPlan::Skip => {}
            PackPlan::Scalar(ty) => self.copy_value(ty, src, dst),
        }
    }

    // @sace-calls ll_words_pack
    /// Pack every field step at its offset of both images.
    fn ll_pack_steps(&mut self, steps: &[PackStep], src: &str, dst: &str) {
        for f in steps {
            let (s, d) = (self.gep(src, f.offset), self.gep(dst, f.offset));
            self.ll_words_pack(&f.plan, &s, &d);
        }
    }

    // @sace-calls scalar_llvm
    // @sace-calls ll_pack_steps
    // @sace-calls ll_tag_arms
    /// Pack a choice: its `repr`-wide tag, then only the fields of the active variant.
    fn ll_words_pack_choice(&mut self, repr: ScalarRepr, variants: &[(i64, Vec<PackStep>)], src: &str, dst: &str) {
        let t = scalar_llvm(repr);
        let raw = self.assign(&format!("load {t}, ptr {src}, align {}", repr.bytes()));
        self.emit(&format!("store {t} {raw}, ptr {dst}, align {}", repr.bytes()));
        let tag = if repr == ScalarRepr::I64 { raw } else { self.assign(&format!("zext {t} {raw} to i64")) };
        self.ll_tag_arms(&tag, variants, "words", |e, steps| e.ll_pack_steps(steps, src, dst));
    }

    /// One `{prefix}_arm` block per `(tag, arm)` entered when `tag` matches, each falling through
    /// to its `{prefix}_next` block.
    fn ll_tag_arms<T>(&mut self, tag: &str, arms: &[(i64, T)], prefix: &str, mut body: impl FnMut(&mut Self, &T)) {
        for (vtag, arm) in arms {
            let hit = self.assign(&format!("icmp eq i64 {tag}, {vtag}"));
            let (yes, next) = (self.label(&format!("{prefix}_arm")), self.label(&format!("{prefix}_next")));
            self.emit(&format!("br i1 {hit}, label %{yes}, label %{next}"));
            self.start_block(&yes);
            body(self, arm);
            self.emit(&format!("br label %{next}"));
            self.start_block(&next);
        }
    }

    // @sace-calls string_const
    // @sace-calls ll_zero_bytes
    // @sace-calls ll_words_fill_kinds
    /// The `[words x i8]` `ChildKind` table operand of `plan` for the canonical image at `staged`.
    fn ll_words_kinds(&mut self, plan: &ChildKindPlan, staged: &str, words: u32) -> String {
        match plan {
            ChildKindPlan::None => "null".to_string(),
            ChildKindPlan::Static(bytes) => self.st.string_const(bytes),
            ChildKindPlan::Walk(walk) => {
                let kinds = self.ll_byte_slot(words);
                self.ll_zero_bytes(&kinds, words, 1);
                self.ll_words_fill_kinds(walk, staged, &kinds, "0");
                kinds
            }
        }
    }

    // @sace-calls ll_kind_steps
    // @sace-calls counted_loop
    // @sace-calls ll_load_tag
    // @sace-calls ll_tag_arms
    /// Store the `ChildKind` byte of every child handle `walk` reaches in the canonical value at
    /// `addr` (word `word` of the slot) into `kinds`.
    fn ll_words_fill_kinds(&mut self, walk: &KindWalk, addr: &str, kinds: &str, word: &str) {
        match walk {
            KindWalk::Leaf(kind) => {
                let at = self.assign(&format!("getelementptr inbounds i8, ptr {kinds}, i64 {word}"));
                self.emit(&format!("store i8 {kind}, ptr {at}, align 1"));
            }
            KindWalk::Fields(steps) => self.ll_kind_steps(steps, addr, kinds, word),
            KindWalk::Array { len, stride, elem } => self.counted_loop(&len.to_string(), |e, i| {
                let at = e.assign(&format!("getelementptr inbounds [{stride} x i8], ptr {addr}, i64 {i}"));
                let off = e.assign(&format!("mul nuw nsw i64 {i}, {}", stride / 8));
                let w = e.assign(&format!("add nuw nsw i64 {off}, {word}"));
                e.ll_words_fill_kinds(elem, &at, kinds, &w);
            }),
            KindWalk::Choice { ty, variants } => {
                let tag = self.ll_load_tag(ty, addr);
                self.ll_tag_arms(&tag, variants, "kinds", |e, steps| e.ll_kind_steps(steps, addr, kinds, word));
            }
            KindWalk::Skip => {}
        }
    }

    // @sace-calls ll_word_plus
    // @sace-calls ll_words_fill_kinds
    /// Walk every field step at its offset (word `word + offset / 8`).
    fn ll_kind_steps(&mut self, steps: &[KindStep], addr: &str, kinds: &str, word: &str) {
        for f in steps {
            let (at, w) = (self.gep(addr, f.offset), ll_word_plus(self, word, f.offset / 8));
            self.ll_words_fill_kinds(&f.walk, &at, kinds, &w);
        }
    }
}
