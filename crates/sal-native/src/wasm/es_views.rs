//! Typed ES2022 linear-memory record view classes emitted alongside the SAL WebAssembly 1.0
//! host loader. Every record reachable from an exported WASM function signature gets a
//! `<Name>View` class backed directly by `DataView` / `TypedArray` over `memory.buffer`;
//! `Secret<T>` fields and secret-qualified records are never exposed.

use sal_core::numeric::IntWidth;
use sal_core::symbols::js::JS_DANGEROUS_PROPS;
use sal_mir::mir::secret_scrub::SecretQual;
use sal_mir::mir::{MirField, MirFunction, MirModule, MirRecord, MirType};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

/// Rendered JS view classes and the `const views = ...;` statement attached to `loaded.views`.
pub(super) struct RenderedViews {
    pub(super) code: String,
    pub(super) map_code: String,
}

/// Shared pointer validation helper emitted once whenever at least one record view is generated.
fn render_view_ptr_helper(rodata_span: Option<(u32, u32)>) -> String {
    let rodata_check = match rodata_span {
        Some((r_base, r_end)) => format!(
            "  if (at < {r_end} && at + bytes > {r_base}) {{\n    throw new RangeError(name + ' pointer must not overlap read-only data [{r_base}, {r_end}), got ' + ptr);\n  }}\n"
        ),
        None => String::new(),
    };
    format!(
        "function _salViewPtr(memory, ptr, bytes, align, name) {{\n  const at = Number(ptr);\n  const buf = memory && memory.buffer;\n  if (!buf || typeof buf.byteLength !== 'number' || !Number.isSafeInteger(at) || at <= 0 || buf.byteLength < at + bytes) {{\n    throw new RangeError(name + ' pointer must address ' + bytes + ' bytes of linear memory above 0, got ' + ptr);\n  }}\n  if ((at % align) !== 0) {{\n    throw new RangeError(name + ' pointer must be ' + align + '-byte aligned, got ' + ptr);\n  }}\n{rodata_check}  return at;\n}}\n"
    )
}

static PLAIN_QUAL: SecretQual = SecretQual::Plain;

// @sace-calls collect_records
// @sace-calls assign_class_names
// @sace-calls render_view_ptr_helper
// @sace-calls render_record_class
// @sace-calls render_views_map
/// Render ES2022 view classes for every non-secret record reachable from `exported` signatures.
pub(super) fn render_record_views(
    mir: &MirModule,
    exported: &[&MirFunction],
    rodata_span: Option<(u32, u32)>,
) -> RenderedViews {
    let records = collect_records(mir, exported);
    if records.is_empty() {
        return RenderedViews {
            code: String::new(),
            map_code: "  const views = Object.freeze(Object.create(null));\n".to_string(),
        };
    }
    let classes = assign_class_names(&records);
    let helper = render_view_ptr_helper(rodata_span);
    let mut code = String::with_capacity(records.len().saturating_mul(384) + helper.len());
    code.push_str(&helper);
    let mut entries = Vec::with_capacity(records.len());
    for rec_name in &records {
        if let (Some(rec), Some(cls)) = (mir.records.get(*rec_name), classes.get(*rec_name)) {
            render_record_class(&mut code, mir, &classes, rec, cls, rodata_span);
            entries.push((*rec_name, cls.as_str()));
        }
    }
    RenderedViews { code, map_code: render_views_map(&entries) }
}

fn render_views_map(entries: &[(&str, &str)]) -> String {
    let mut out = String::from("  const views = Object.freeze(Object.assign(Object.create(null), {\n");
    for &(rec_name, cls) in entries {
        let key = format!("{rec_name:?}");
        let prop = match rec_name {
            "__proto__" => format!("[{key}]"),
            name if name.contains("::") => key,
            name => name.to_string(),
        };
        let _ = writeln!(out, "    {prop}: {cls},");
    }
    out.push_str("  }));\n");
    out
}

// @sace-calls collect_type
/// Collect every record name referenced by an exported parameter or return type (transitively
/// through non-secret fields, arrays, slices, and choice payloads), in sorted order.
fn collect_records<'m>(mir: &'m MirModule, exported: &[&MirFunction]) -> BTreeSet<&'m str> {
    let mut out: BTreeSet<&'m str> = BTreeSet::new();
    for f in exported {
        for p in &f.params {
            let qual = mir.scrubs.place_qual(&f.name, &p.name, &[]);
            collect_type(mir, &p.ty, qual, &mut out);
        }
        let ret_qual = mir.scrubs.ret_qual(&f.name);
        collect_type(mir, &f.ret, ret_qual, &mut out);
    }
    out
}

// @sace-calls field_qual
// @sace-calls collect_type
fn collect_type<'m>(mir: &'m MirModule, ty: &MirType, qual: &SecretQual, out: &mut BTreeSet<&'m str>) {
    if matches!(qual, SecretQual::Secret(_)) {
        return;
    }
    match ty {
        MirType::Record(name) => {
            let Some((key, rec)) = mir.records.get_key_value(name.as_str()) else {
                return;
            };
            if !out.insert(key.as_str()) {
                return;
            }
            for (idx, field) in rec.fields.iter().enumerate() {
                let fqual = field_qual(mir, key, 0, idx);
                if !fqual.has_secret() {
                    collect_type(mir, &field.ty, fqual, out);
                }
            }
        }
        MirType::Array(elem, _) | MirType::Slice(elem) => {
            let elem_qual = qual.project_elem(0);
            collect_type(mir, elem, &elem_qual, out);
        }
        MirType::Choice(name) => {
            let Some(choice) = mir.choices.get(name.as_str()) else {
                return;
            };
            for (vi, variant) in choice.variants.iter().enumerate() {
                for (fi, field) in variant.fields.iter().enumerate() {
                    let fqual = field_qual(mir, name, vi, fi);
                    if !fqual.has_secret() {
                        collect_type(mir, &field.ty, fqual, out);
                    }
                }
            }
        }
        _ => {}
    }
}

fn field_qual<'m>(mir: &'m MirModule, agg: &str, row: usize, idx: usize) -> &'m SecretQual {
    mir.scrubs
        .fields
        .get(agg)
        .and_then(|rows| rows.get(row))
        .and_then(|r| r.get(idx))
        .unwrap_or(&PLAIN_QUAL)
}

/// Deterministic, collision-free JS class name (`<SanitizedName>View`) for each record.
fn assign_class_names<'m>(records: &BTreeSet<&'m str>) -> BTreeMap<&'m str, String> {
    let mut classes: BTreeMap<&'m str, String> = BTreeMap::new();
    let mut used: BTreeSet<String> = BTreeSet::from(["DataView".to_string()]);
    for &rec_name in records {
        let mut base = String::with_capacity(rec_name.len() + 4);
        for ch in rec_name.replace("::", "_").chars() {
            base.push(if ch.is_ascii_alphanumeric() || ch == '_' { ch } else { '_' });
        }
        if base.is_empty() || base.as_bytes().first().is_some_and(u8::is_ascii_digit) {
            base.insert_str(0, "Sal");
        }
        base.push_str("View");
        let mut candidate = base.clone();
        let mut suffix = 2u32;
        while !used.insert(candidate.clone()) {
            candidate = format!("{base}_{suffix}");
            suffix = suffix.saturating_add(1);
        }
        classes.insert(rec_name, candidate);
    }
    classes
}

fn is_blocked_field(name: &str) -> bool {
    name.is_empty()
        || JS_DANGEROUS_PROPS.contains(&name)
        || matches!(name, "ptr" | "_memory")
        || !name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
        || name.as_bytes().first().is_some_and(u8::is_ascii_digit)
}

fn addr_expr(offset: u32) -> String {
    if offset == 0 {
        "this.#ptr".to_string()
    } else {
        format!("this.#ptr + {offset}")
    }
}

/// Matching `TypedArray` constructor for a scalar element type in `Array<T, N>`.
const fn typed_array_ctor(elem: &MirType) -> Option<&'static str> {
    match elem {
        MirType::Int(IntWidth::Int8) => Some("Int8Array"),
        MirType::Int(IntWidth::UInt8) | MirType::Bool => Some("Uint8Array"),
        MirType::Int(IntWidth::Int16) => Some("Int16Array"),
        MirType::Int(IntWidth::UInt16) => Some("Uint16Array"),
        MirType::Int(IntWidth::Int32) => Some("Int32Array"),
        MirType::Int(IntWidth::UInt32) => Some("Uint32Array"),
        MirType::Int(IntWidth::Int64) => Some("BigInt64Array"),
        MirType::Int(IntWidth::UInt64) => Some("BigUint64Array"),
        MirType::Float32 => Some("Float32Array"),
        MirType::Float64 => Some("Float64Array"),
        _ => None,
    }
}

// @sace-calls field_qual
// @sace-calls render_field
fn render_record_class(
    out: &mut String,
    mir: &MirModule,
    classes: &BTreeMap<&str, String>,
    rec: &MirRecord,
    cls: &str,
    rodata_span: Option<(u32, u32)>,
) {
    let align = rec.align.max(1);
    let _ = writeln!(out, "export class {cls} {{");
    let _ = writeln!(out, "  static BYTES = {};", rec.size);
    let _ = writeln!(out, "  static ALIGN = {align};");
    out.push_str("  #memory;\n  #ptr;\n  #buf = null;\n  #view = null;\n");
    let _ = writeln!(
        out,
        "  constructor(memory, ptr) {{\n    this.#memory = memory;\n    this.#ptr = _salViewPtr(memory, ptr, {cls}.BYTES, {cls}.ALIGN, {cls:?});\n  }}"
    );
    out.push_str("  get ptr() { return this.#ptr; }\n  get _memory() { return this.#memory; }\n");
    let rodata_guard = match rodata_span {
        Some((r_base, r_end)) => format!(
            "      if (this.#ptr < {r_end} && this.#ptr + {cls}.BYTES > {r_base}) throw new RangeError({cls:?} + ' overlaps read-only data');\n"
        ),
        None => String::new(),
    };
    let _ = writeln!(
        out,
        "  #dv() {{\n    const buf = this.#memory.buffer;\n    if (this.#buf !== buf) {{\n      if (buf.byteLength < this.#ptr + {cls}.BYTES) throw new RangeError({cls:?} + ' out of linear memory bounds');\n{rodata_guard}      this.#buf = buf;\n      this.#view = new globalThis.DataView(buf);\n    }}\n    return this.#view;\n  }}"
    );
    for (idx, field) in rec.fields.iter().enumerate() {
        if field_qual(mir, &rec.name, 0, idx).has_secret() {
            continue;
        }
        render_field(out, mir, classes, field);
    }
    out.push_str("}\n");
}

// @sace-calls is_blocked_field
// @sace-calls addr_expr
// @sace-calls typed_array_ctor
// @sace-calls render_scalar_field
fn render_field(out: &mut String, mir: &MirModule, classes: &BTreeMap<&str, String>, field: &MirField) {
    if is_blocked_field(&field.name) {
        return;
    }
    let name = &field.name;
    let addr = addr_expr(field.offset);
    match &field.ty {
        MirType::Bool => {
            let _ = writeln!(out, "  get {name}() {{ return this.#dv().getUint8({addr}) !== 0; }}");
            let _ = writeln!(out, "  set {name}(v) {{ this.#dv().setUint8({addr}, v ? 1 : 0); }}");
        }
        MirType::Int(IntWidth::Int128 | IntWidth::UInt128) => {
            let signed = matches!(field.ty, MirType::Int(IntWidth::Int128));
            let bits = "(dv.getBigUint64(at + 8, true) << 64n) | dv.getBigUint64(at, true)";
            let ret = if signed { format!("BigInt.asIntN(128, {bits})") } else { bits.to_string() };
            let _ = writeln!(out, "  get {name}() {{ const dv = this.#dv(), at = {addr}; return {ret}; }}");
            let _ = writeln!(
                out,
                "  set {name}(v) {{ const dv = this.#dv(), at = {addr}, b = BigInt.asUintN(128, BigInt(v)); dv.setBigUint64(at, BigInt.asUintN(64, b), true); dv.setBigUint64(at + 8, b >> 64n, true); }}"
            );
        }
        MirType::Int(_) | MirType::Float32 | MirType::Float64 => render_scalar_field(out, name, &addr, &field.ty),
        MirType::Array(elem, len) => {
            if let Some(ctor) = typed_array_ctor(elem) {
                let _ = writeln!(out, "  get {name}() {{ return new globalThis.{ctor}(this.#dv().buffer, {addr}, {len}); }}");
            } else if let MirType::Record(nested) = elem.as_ref()
                && let (Some(nested_cls), Some(nested_rec)) = (classes.get(nested.as_str()), mir.records.get(nested.as_str()))
            {
                let stride = nested_rec.size;
                let _ = writeln!(
                    out,
                    "  get {name}() {{ return Array.from({{ length: {len} }}, (_, i) => new {nested_cls}(this.#memory, {addr} + i * {stride})); }}"
                );
            }
        }
        MirType::Record(nested) => {
            if let Some(nested_cls) = classes.get(nested.as_str()) {
                let _ = writeln!(out, "  get {name}() {{ return new {nested_cls}(this.#memory, {addr}); }}");
            }
        }
        _ => {}
    }
}

fn render_scalar_field(out: &mut String, name: &str, addr: &str, ty: &MirType) {
    let (get_fn, set_fn, conv, le) = match ty {
        MirType::Int(IntWidth::Int8) => ("getInt8", "setInt8", "Number(v)", false),
        MirType::Int(IntWidth::UInt8) => ("getUint8", "setUint8", "Number(v)", false),
        MirType::Int(IntWidth::Int16) => ("getInt16", "setInt16", "Number(v)", true),
        MirType::Int(IntWidth::UInt16) => ("getUint16", "setUint16", "Number(v)", true),
        MirType::Int(IntWidth::Int32) => ("getInt32", "setInt32", "Number(v)", true),
        MirType::Int(IntWidth::UInt32) => ("getUint32", "setUint32", "Number(v)", true),
        MirType::Int(IntWidth::Int64) => ("getBigInt64", "setBigInt64", "BigInt(v)", true),
        MirType::Int(IntWidth::UInt64) => ("getBigUint64", "setBigUint64", "BigInt(v)", true),
        MirType::Float32 => ("getFloat32", "setFloat32", "Number(v)", true),
        MirType::Float64 => ("getFloat64", "setFloat64", "Number(v)", true),
        _ => return,
    };
    let tail = if le { ", true" } else { "" };
    let _ = writeln!(out, "  get {name}() {{ return this.#dv().{get_fn}({addr}{tail}); }}");
    let _ = writeln!(out, "  set {name}(v) {{ this.#dv().{set_fn}({addr}, {conv}{tail}); }}");
}
