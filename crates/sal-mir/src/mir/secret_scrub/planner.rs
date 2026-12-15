//! Flat `Secret<T>` scrub-obligation collector behind [`super::scrub_plan`]: walks a value's
//! representation layout and its [`SecretQual`]s once, records byte ranges / handle buffers /
//! `Own` payloads at their offsets (with choice-tag guards for handles), then orders and
//! coalesces them into a [`ScrubTarget`].

use super::{ScrubField, ScrubTarget, SecretHandleKind, SecretQual, TagGuard, holds};
use crate::mir::{MirModule, MirType};
use std::collections::BTreeSet;

/// `(size, align)` of `ty`.
fn layout(mir: &MirModule, ty: &MirType) -> (u32, u32) {
    (mir.size_of(ty), mir.align_of(ty))
}

/// Flat obligation collector; `boxes` are the `Own` payloads being planned (a repeat is a gap).
pub(super) struct Planner<'m> {
    mir: &'m MirModule,
    fields: Vec<ScrubField>,
    boxes: Vec<(MirType, SecretQual)>,
}

impl<'m> Planner<'m> {
    pub(super) const fn new(mir: &'m MirModule, boxes: Vec<(MirType, SecretQual)>) -> Self {
        Planner { mir, fields: Vec::new(), boxes }
    }

    fn push(&mut self, offset: u32, guards: &[TagGuard], target: ScrubTarget) {
        self.fields.push(ScrubField { offset, guards: guards.to_vec(), target });
    }

    // @sace-calls push
    // @sace-calls walk
    /// Enter a `Secret` region at `at`: zero all of its bytes, then walk it for handles and boxes.
    fn enter_secret(&mut self, ty: &MirType, qual: &SecretQual, at: u32, guards: &[TagGuard]) -> Result<(), String> {
        if !matches!(ty, MirType::String | MirType::Bytes | MirType::Own(_) | MirType::Unit) {
            let (bytes, align) = layout(self.mir, ty);
            self.push(at, &[], ScrubTarget::StackBytes { bytes, align });
        }
        self.walk(ty, qual, at, true, guards)
    }

    // @sace-calls layout
    // @sace-calls holds
    // @sace-calls push
    // @sace-calls qual_row
    // @sace-calls enter_secret
    // @sace-calls walk_array
    // @sace-calls project_elem
    // @sace-calls finish
    // @sace-calls new
    /// Collect the obligations of a `ty` value qualified by `qual` at byte `at`; `secret` =
    /// inside a `Secret`.
    pub(super) fn walk(&mut self, ty: &MirType, qual: &SecretQual, at: u32, secret: bool, guards: &[TagGuard]) -> Result<(), String> {
        let mir = self.mir;
        if let SecretQual::Secret(inner) = qual {
            return if secret { self.walk(ty, inner, at, true, guards) } else { self.enter_secret(ty, inner, at, guards) };
        }
        match ty {
            MirType::String | MirType::Bytes if secret => {
                let kind = if *ty == MirType::String { SecretHandleKind::String } else { SecretHandleKind::Bytes };
                self.push(at, guards, ScrubTarget::HandleBuffer { kind });
            }
            MirType::Decimal | MirType::Handle | MirType::Container(..) if secret || holds(mir, ty, qual, &mut BTreeSet::new()) => {
                return Err(format!("`Secret` inside runtime-managed `{ty:?}` storage cannot be scrubbed"));
            }
            MirType::Own(inner) if secret || holds(mir, inner, &qual.project_elem(0), &mut BTreeSet::new()) => {
                let payload = qual.project_elem(0);
                let key = ((**inner).clone(), payload.clone());
                if self.boxes.contains(&key) {
                    return Err(format!("recursive `Own<{inner:?}>` payload holds a `Secret`"));
                }
                let mut sub = Planner::new(mir, self.boxes.clone());
                sub.boxes.push(key);
                if secret { sub.enter_secret(inner, &payload, 0, &[])? } else { sub.walk(inner, &payload, 0, false, &[])? }
                if let Some(payload) = sub.finish(inner) {
                    self.push(at, guards, ScrubTarget::OwnBox { payload: Box::new(payload) });
                }
            }
            MirType::Record(n) => {
                for (f, q) in mir.records.get(n).into_iter().flat_map(|r| mir.scrubs.qual_row(n, 0, &r.fields)) {
                    self.walk(&f.ty, q, at.saturating_add(f.offset), secret, guards)?;
                }
            }
            MirType::Choice(n) => {
                for (c, (row, v)) in mir.choices.get(n).into_iter().flat_map(|c| (0..).zip(&c.variants).map(move |rv| (c, rv))) {
                    let mut inner = guards.to_vec();
                    inner.push(TagGuard { tag_offset: at, tag_bytes: c.tag_bytes, tag: v.tag });
                    for (f, q) in mir.scrubs.qual_row(n, row, &v.fields) {
                        self.walk(&f.ty, q, at.saturating_add(f.offset), secret, &inner)?;
                    }
                }
            }
            MirType::Array(elem, len) => self.walk_array(elem, &qual.project_elem(0), *len, at, secret, guards)?,
            _ => {}
        }
        Ok(())
    }

    // @sace-calls new
    // @sace-calls push
    // @sace-calls walk
    /// Plan one element at offset 0, then replicate it at every stride (outer `guards` first).
    fn walk_array(&mut self, elem: &MirType, qual: &SecretQual, len: usize, at: u32, secret: bool, guards: &[TagGuard]) -> Result<(), String> {
        let mut sub = Planner::new(self.mir, self.boxes.clone());
        sub.walk(elem, qual, 0, secret, &[])?;
        let ((stride, align), len) = (layout(self.mir, elem), u32::try_from(len).unwrap_or(u32::MAX));
        match sub.fields.as_slice() {
            [] => {}
            [ScrubField { offset: 0, target: ScrubTarget::StackBytes { bytes, .. }, .. }] if *bytes == stride => {
                self.push(at, &[], ScrubTarget::StackBytes { bytes: stride.saturating_mul(len), align });
            }
            fields => {
                for base in (0..len).map(|i| at.saturating_add(i.saturating_mul(stride))) {
                    for f in fields {
                        let shift = f.guards.iter().map(|g| TagGuard { tag_offset: g.tag_offset.saturating_add(base), ..*g });
                        let bytes = matches!(f.target, ScrubTarget::StackBytes { .. });
                        let guards = if bytes { Vec::new() } else { guards.iter().copied().chain(shift).collect() };
                        self.fields.push(ScrubField { offset: base.saturating_add(f.offset), guards, target: f.target.clone() });
                    }
                }
            }
        }
        Ok(())
    }

    // @sace-calls layout
    /// Order (handles / boxes, then bytes), coalesce adjacent byte ranges, and pick the shape.
    pub(super) fn finish(mut self, ty: &MirType) -> Option<ScrubTarget> {
        self.fields.sort_by_key(|f| (matches!(f.target, ScrubTarget::StackBytes { .. }), f.offset));
        let mut out: Vec<ScrubField> = Vec::new();
        for f in self.fields {
            if let (Some(last), ScrubTarget::StackBytes { bytes, .. }) = (out.last_mut(), &f.target)
                && let ScrubTarget::StackBytes { bytes: prev, .. } = &mut last.target
                && last.offset.saturating_add(*prev) >= f.offset
            {
                *prev = (*prev).max(f.offset.saturating_add(*bytes).saturating_sub(last.offset));
                continue;
            }
            out.push(f);
        }
        match out.as_slice() {
            [] => None,
            [ScrubField { offset: 0, guards, target }] if guards.is_empty() => match target {
                ScrubTarget::StackBytes { bytes, .. } if *bytes == layout(self.mir, ty).0 => Some(target.clone()),
                ScrubTarget::HandleBuffer { .. } | ScrubTarget::OwnBox { .. } if !ty.is_aggregate() => Some(target.clone()),
                _ => Some(ScrubTarget::AggregateFields(out)),
            },
            _ => Some(ScrubTarget::AggregateFields(out)),
        }
    }
}
