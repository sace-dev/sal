//! `Secret<T>` scrubs in Cranelift IR (SAL 1.1.4 §1.6), shared by the JIT and the AOT object
//! backend: a mechanical loop over the [`ScrubOpPlan`] `sal-mir` orders for a secret `Drop`
//! (runtime scrubs behind one branch per guard, the `Own` release, then `notrap` zero stores:
//! 8-byte words then a 4 / 2 / 1-byte tail, a counted loop above 64 bytes). Cranelift never
//! eliminates dead stores, so the zeroing survives every optimization level. A secret scalar
//! `let` lives in a stack slot for its whole scope, so there is storage to scrub (other scalar
//! bindings are register values; register residue is out of scope). The same zeroing covers
//! copies `SAL-MIR` cannot name: a returned secret local after the result copy, `own` /
//! `unbox` staging buffers and `arraySet` element slots (Stress Wave 3).

use super::JitError;
use super::driver::scalar_type;
use super::lower::{Addr, FnLowerer, Local, PlaceRef};
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{AbiParam, InstBuilder, MemFlagsData, Value, types};
use cranelift_module::{Linkage, Module as ClifModule};
use sal_mir::mir::secret_scrub::{ScrubGuard, ScrubOp, ScrubOpPlan, SecretQual, is_secret_local, place_value_qual, return_scrub, zeroing_scrub};
use sal_mir::mir::{MirExpr, MirExprKind, MirPlace, MirType};

/// Where a dying value lives: memory at an address, or a register-held handle word.
#[derive(Clone, Copy)]
enum ClifAt {
    Mem(Value),
    Word(Value),
}

/// `i32` displacement of a plan offset.
fn disp(offset: u32) -> i32 {
    i32::try_from(offset).unwrap_or(i32::MAX)
}

impl<M: ClifModule> FnLowerer<'_, '_, '_, M> {
    // @sace-calls is_secret_local
    // @sace-calls scalar_type
    /// Bind the scalar `let name = value`: a stack slot for a secret binding, else a variable.
    pub fn clif_bind_scalar(&mut self, name: &str, ty: &MirType, value: &MirExpr) -> Result<Local, JitError> {
        let v = self.scalar(value)?;
        if is_secret_local(self.mir(), self.f, name) {
            let slot = self.new_slot(ty);
            let addr = self.addr(Addr::Slot(slot));
            self.clif_store_scalar(ty, v, addr);
            return Ok(Local::Mem(Addr::Slot(slot)));
        }
        let var = self.b.declare_var(scalar_type(ty));
        self.b.def_var(var, v);
        Ok(Local::Var(var))
    }

    // @sace-calls clif_guarded
    // @sace-calls clif_word
    // @sace-calls clif_scrub_call
    // @sace-calls clif_release
    // @sace-calls clif_zero_span
    // @sace-calls clif_scrub_ops
    /// Run `plan` for the dead value of type `ty` at `pref` (a register place zeroes nothing).
    /// A dead `Own` handle that is already null (moved out by `unbox(take ..)`) skips the whole
    /// plan: no runtime call runs, so no callee prologue (`push %rax` alignment pads on x86-64)
    /// can spill a secret word a preceding copy left in a caller-saved register (Neon C P0-1).
    pub fn clif_scrub(&mut self, plan: &ScrubOpPlan, pref: PlaceRef, ty: &MirType) -> Result<(), JitError> {
        let base = match pref {
            PlaceRef::Var(var) => ClifAt::Word(self.b.use_var(var)),
            PlaceRef::Mem(addr) => ClifAt::Mem(addr),
        };
        if matches!(ty, MirType::Own(_)) && plan.calls_runtime() {
            return self.clif_guarded(base, &[ScrubGuard::Live(vec![0])], |l| l.clif_scrub_ops(plan, base, pref, ty));
        }
        self.clif_scrub_ops(plan, base, pref, ty)
    }

    // @sace-calls clif_guarded
    // @sace-calls clif_word
    // @sace-calls clif_scrub_call
    // @sace-calls clif_release
    // @sace-calls clif_zero_span
    /// The steps of `plan` in order over the value at `base` / `pref`.
    fn clif_scrub_ops(&mut self, plan: &ScrubOpPlan, base: ClifAt, pref: PlaceRef, ty: &MirType) -> Result<(), JitError> {
        for op in &plan.ops {
            match (op, pref) {
                (ScrubOp::RuntimeScrub { symbol, at, guards }, _) => self.clif_guarded(base, guards, |l| {
                    let h = l.clif_word(base, at)?;
                    l.clif_scrub_call(symbol, h)
                })?,
                (ScrubOp::OwnDrop, _) => self.clif_release(pref, ty)?,
                (ScrubOp::VolatileZero { offset, bytes, .. }, PlaceRef::Mem(addr)) => self.clif_zero_span(addr, *offset, *bytes)?,
                (ScrubOp::VolatileZero { .. }, PlaceRef::Var(_)) => {}
            }
        }
        Ok(())
    }

    // @sace-calls return_scrub
    // @sace-calls clif_scrub
    /// `Return(value)` just copied an aggregate secret local into the result slot: zero it
    /// (Stress P0-09: a `$ret` / `result` copy never outlives the frame).
    pub fn clif_return_scrub(&mut self, value: &MirExpr) -> Result<(), JitError> {
        let Some(plan) = return_scrub(self.mir(), &self.f.name, value) else { return Ok(()) };
        let Some((Local::Mem(a), _)) = (match &value.kind {
            MirExprKind::Local(n) => self.locals.get(n).cloned(),
            _ => None,
        }) else {
            return Ok(());
        };
        let addr = self.addr(a);
        self.clif_scrub(&plan, PlaceRef::Mem(addr), &value.ty)
    }

    // @sace-calls place_value_qual
    // @sace-calls clif_staging_scrub
    /// An aggregate assignment to `place` staged its value in the slot at `tmp` (copied into
    /// the place since): zero it when the place holds a secret (Stress P0-09).
    pub fn clif_assign_scrub(&mut self, place: &MirPlace, tmp: Value, ty: &MirType) -> Result<(), JitError> {
        let qual = place_value_qual(self.mir(), self.f, place);
        self.clif_staging_scrub(tmp, ty, &qual)
    }

    // @sace-calls zeroing_scrub
    // @sace-calls clif_scrub
    /// A staging buffer at `addr` that held a `ty` value qualified `qual` is dead: zero its
    /// secret bytes (`own` / `unbox` word buffers).
    pub fn clif_staging_scrub(&mut self, addr: Value, ty: &MirType, qual: &SecretQual) -> Result<(), JitError> {
        match zeroing_scrub(self.mir(), ty, qual) {
            Some(plan) => self.clif_scrub(&plan, PlaceRef::Mem(addr), ty),
            None => Ok(()),
        }
    }

    // @sace-calls clif_scrub
    // @sace-calls copy_bytes
    /// `arraySet` of aggregate `elem` from `staged` into the slot at `at`: a secret element
    /// (`plan`, [`sal_mir::mir::secret_scrub::elem_scrub`]) has its old slot zeroed before the
    /// copy (Stress P0-10) and the staged copy zeroed after it.
    pub fn clif_elem_store(&mut self, plan: Option<&ScrubOpPlan>, at: Value, staged: Value, elem: &MirType) -> Result<(), JitError> {
        if let Some(plan) = plan {
            self.clif_scrub(plan, PlaceRef::Mem(at), elem)?;
        }
        self.copy_bytes(staged, at, self.mir().size_of(elem));
        match plan {
            Some(plan) => self.clif_scrub(plan, PlaceRef::Mem(staged), elem),
            None => Ok(()),
        }
    }

    // @sace-calls rt
    /// The 8-byte word at `path` of the value at `base` (box payload words through
    /// `sal_rt_own_get_word`).
    fn clif_word(&mut self, base: ClifAt, path: &[u32]) -> Result<Value, JitError> {
        let (first, boxed) = path.split_first().map_or((0, &[][..]), |(f, rest)| (*f, rest));
        let mut word = match base {
            ClifAt::Mem(addr) => self.b.ins().load(types::I64, MemFlagsData::new().with_notrap(), addr, disp(first)),
            ClifAt::Word(h) => h,
        };
        for off in boxed {
            let slot = self.b.ins().iconst(types::I64, i64::from(off / 8));
            word = self.rt("sal_rt_own_get_word", &[word, slot])?;
        }
        Ok(word)
    }

    /// Call the `void (i64)` runtime scrub `symbol` on handle `h`.
    pub(super) fn clif_scrub_call(&mut self, symbol: &str, h: Value) -> Result<(), JitError> {
        let mut sig = self.module.make_signature();
        sig.params.push(AbiParam::new(types::I64));
        let id = self.module.declare_function(symbol, Linkage::Import, &sig).map_err(|e| self.lower_err(format!("import `{symbol}`: {e}")))?;
        let callee = self.module.declare_func_in_func(id, self.b.func);
        self.b.ins().call(callee, &[h]);
        Ok(())
    }

    // @sace-calls clif_word
    // @sace-calls clif_uload
    /// `i8` flag "`guard` holds" for the value at `base`.
    fn clif_guard(&mut self, base: ClifAt, guard: &ScrubGuard) -> Result<Value, JitError> {
        let (at, bytes, tag) = match guard {
            ScrubGuard::Live(path) => {
                let h = self.clif_word(base, path)?;
                return Ok(self.b.ins().icmp_imm_s(IntCC::NotEqual, h, 0));
            }
            ScrubGuard::Tag { at, bytes, tag } => (at, *bytes, *tag),
        };
        let value = if let (ClifAt::Mem(addr), [off]) = (base, at.as_slice()) {
            self.clif_uload(types::I64, bytes, addr, disp(*off))
        } else {
            let off = at.last().copied().unwrap_or(0);
            let word_at: Vec<u32> = at.iter().take(at.len().saturating_sub(1)).copied().chain([off & !7]).collect();
            let word = self.clif_word(base, &word_at)?;
            let shift = self.b.ins().iconst(types::I64, i64::from((off % 8) * 8));
            let low = self.b.ins().ushr(word, shift);
            let mask = self.b.ins().iconst(types::I64, if bytes >= 8 { -1 } else { (1_i64 << (bytes * 8)) - 1 });
            self.b.ins().band(low, mask)
        };
        Ok(self.b.ins().icmp_imm_s(IntCC::Equal, value, tag))
    }

    // @sace-calls clif_guard
    /// Run `body` behind one branch per guard, in order (a later guard reads only once the
    /// earlier ones hold).
    fn clif_guarded(&mut self, base: ClifAt, guards: &[ScrubGuard], body: impl FnOnce(&mut Self) -> Result<(), JitError>) -> Result<(), JitError> {
        if guards.is_empty() {
            return body(self);
        }
        let next = self.b.create_block();
        for guard in guards {
            let hold = self.clif_guard(base, guard)?;
            let yes = self.b.create_block();
            self.b.ins().brif(hold, yes, &[], next, &[]);
            self.b.switch_to_block(yes);
        }
        body(self)?;
        self.b.ins().jump(next, &[]);
        self.b.switch_to_block(next);
        Ok(())
    }

    // @sace-calls for_each_index
    // @sace-calls index_addr
    /// Zero `bytes` bytes at `addr + offset` with `notrap` stores (a word loop above 64 bytes).
    fn clif_zero_span(&mut self, addr: Value, offset: u32, bytes: u32) -> Result<(), JitError> {
        let flags = MemFlagsData::new().with_notrap();
        let base = self.at(addr, offset);
        let looped = if bytes > 64 { bytes / 8 } else { 0 };
        if looped > 0 {
            let n = self.b.ins().iconst(types::I64, i64::from(looped));
            self.for_each_index(n, |l, i| {
                let at = l.index_addr(base, i, 8);
                let zero = l.b.ins().iconst(types::I64, 0);
                l.b.ins().store(flags, zero, at, 0);
                Ok(())
            })?;
        }
        let mut off = looped * 8;
        for (width, ty) in [(8, types::I64), (4, types::I32), (2, types::I16), (1, types::I8)] {
            while bytes - off >= width {
                let zero = self.b.ins().iconst(ty, 0);
                self.b.ins().store(flags, zero, base, disp(off));
                off += width;
            }
        }
        Ok(())
    }
}
