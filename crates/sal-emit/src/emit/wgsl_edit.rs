//! WGSL identifiers and wrappers. Core WGSL only lets a pointer to a whole `var` be passed to
//! a function, so a call passing `edit record.field` goes through a wrapper that copies the
//! field into a local, calls the callee, and writes the local back; two `edit` fields of one
//! root (`swap(edit bank.low, edit bank.high)`) share the root pointer. A record constructor
//! whose named arguments are out of field order goes through a wrapper taking them in source
//! order, so they still evaluate left to right.

use super::wgsl_check::wgsl_type_of;
use super::wgsl_expr::WgslFn;
use super::{TARGET, wgsl_fn_ident};
use super::glsl_syntax::{GpuLang, glsl_decl, glsl_fn_ident};
use crate::emit::{EmitError, unsupported};
use sal_mir::mir::{MirFunction, MirRecord, MirType};
use sal_core::ast::ParamMode;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

#[derive(PartialEq, Eq, PartialOrd, Ord)]
enum WgslWrapperKey {
    Edit(String, Vec<(usize, String, String)>),
    Record(String, Vec<usize>),
}

/// Wrapper registry. Every user name of the module stays reserved, because a local may shadow
/// a module function; wrappers are emitted right before their first user.
pub(super) struct WgslWrappers {
    occupied: BTreeSet<String>,
    names: BTreeMap<WgslWrapperKey, String>,
    pending: Vec<String>,
}

impl WgslWrappers {
    pub(super) const fn with_reserved(occupied: BTreeSet<String>) -> Self {
        Self { occupied, names: BTreeMap::new(), pending: Vec::new() }
    }

    /// `stem`, or `stem_<n>` for the first `n` not taken by a user name or wrapper.
    pub(super) fn available_name(&self, stem: &str) -> String {
        let mut name = stem.to_owned();
        let mut suffix = 0;
        while self.occupied.contains(&name) {
            suffix += 1;
            name = format!("{stem}_{suffix}");
        }
        name
    }

    /// The wrapper for `key`, declaring `<head><name><declaration>` (WGSL `head`: `fn `, GLSL:
    /// the return type) the first time.
    // @sace-calls available_name
    fn register_wgsl_wrapper(&mut self, key: WgslWrapperKey, stem: &str, (head, declaration): (&str, &str)) -> String {
        if let Some(name) = self.names.get(&key) {
            return name.clone();
        }
        let name = self.available_name(stem);
        self.pending.push(format!("{head}{name}{declaration}"));
        self.occupied.insert(name.clone());
        self.names.insert(key, name.clone());
        name
    }

    pub(super) fn emit_pending(&mut self, out: &mut String) {
        self.pending.drain(..).for_each(|declaration| out.push_str(&declaration));
    }
}

/// WGSL spelling of a SAL identifier. Keywords, reserved words and predeclared names get a
/// `sal_` prefix. WGSL also rejects `_` and every `__`-prefixed name, which `sal-mir`
/// synthesizes (`__sal_closure_0`, `__sal_ho_0`, `__sal_eq_T`, ...): any name starting with `_`
/// or with the `sal_esc` escape prefix itself gets `sal_esc` prepended, so the escape stays
/// injective (`__x` becomes `sal_esc__x`, and a user `sal_esc__x` becomes `sal_escsal_esc__x`).
pub(super) fn wgsl_ident(name: &str) -> String {
    match name {
        // WGSL 1.0 §15.1 keywords
        "alias" | "break" | "case" | "const" | "const_assert" | "continue" | "continuing"
        | "default" | "diagnostic" | "discard" | "else" | "enable" | "false" | "fn" | "for"
        | "if" | "let" | "loop" | "override" | "requires" | "return" | "struct" | "switch"
        | "true" | "var" | "while"
        // WGSL 1.0 §15.2 reserved words & Naga-reserved words
        | "NULL" | "Self" | "abstract" | "alignas" | "alignof" | "as" | "asm" | "asm_fragment"
        | "async" | "attribute" | "auto" | "await" | "become" | "binding_array" | "cast"
        | "catch" | "class" | "co_await" | "co_return" | "co_yield" | "coherent"
        | "column_major" | "common" | "compile" | "compile_fragment" | "concept" | "const_cast"
        | "consteval" | "constexpr" | "constinit" | "crate" | "debugger" | "decltype"
        | "delete" | "demote" | "demote_to_helper" | "do" | "dynamic_cast" | "enum"
        | "explicit" | "export" | "extends" | "extern" | "external" | "fallthrough" | "filter"
        | "final" | "finally" | "friend" | "from" | "fxgroup" | "get" | "goto" | "groupshared"
        | "highp" | "impl" | "implements" | "import" | "in" | "inline" | "instanceof"
        | "interface" | "is" | "layout" | "lowp" | "macro" | "macro_rules" | "match"
        | "mediump" | "meta" | "mod" | "module" | "move" | "mut" | "mutable" | "namespace"
        | "new" | "nil" | "noexcept" | "noinline" | "nointerpolation" | "noperspective"
        | "null" | "nullptr" | "object" | "of" | "operator" | "package" | "packoffset"
        | "partition" | "pass" | "patch" | "pixelfragment" | "precise" | "precision"
        | "premerge" | "priv" | "protected" | "pub" | "public" | "readonly" | "ref"
        | "regardless" | "register" | "reinterpret_cast" | "require" | "resource"
        | "restrict" | "self" | "set" | "shared" | "signed" | "sizeof" | "smooth" | "snorm"
        | "static" | "static_assert" | "static_cast" | "std" | "subroutine" | "super"
        | "target" | "template" | "this" | "thread_local" | "throw" | "trait" | "try" | "type"
        | "typedef" | "typeid" | "typename" | "typeof" | "union" | "unless" | "unorm"
        | "unsafe" | "unsigned" | "unsized" | "use" | "using" | "varying" | "virtual" | "void"
        | "volatile" | "wgsl" | "where" | "with" | "writeonly" | "yield"
        // WGSL 1.0 predeclared scalar, vector, matrix, container, sampler & builtin names
        | "bool" | "i32" | "u32" | "f32" | "f16"
        | "vec2" | "vec3" | "vec4"
        | "vec2f" | "vec2i" | "vec2u" | "vec2h"
        | "vec3f" | "vec3i" | "vec3u" | "vec3h"
        | "vec4f" | "vec4i" | "vec4u" | "vec4h"
        | "mat2x2" | "mat2x3" | "mat2x4" | "mat3x2" | "mat3x3" | "mat3x4"
        | "mat4x2" | "mat4x3" | "mat4x4"
        | "mat2x2f" | "mat2x3f" | "mat2x4f" | "mat3x2f" | "mat3x3f" | "mat3x4f"
        | "mat4x2f" | "mat4x3f" | "mat4x4f"
        | "mat2x2h" | "mat2x3h" | "mat2x4h" | "mat3x2h" | "mat3x3h" | "mat3x4h"
        | "mat4x2h" | "mat4x3h" | "mat4x4h"
        | "array" | "atomic" | "ptr" | "sampler" | "sampler_comparison" | "bitcast" => {
            format!("sal_{name}")
        }
        other if other.starts_with("texture_") => format!("sal_{other}"),
        other if other.starts_with('_') || other.starts_with("sal_esc") => format!("sal_esc{other}"),
        _ => name.to_string(),
    }
}

/// Register the wrapper for a call to `callee` whose `fields` (argument index, root local,
/// `.a.b` path) edit record fields, and return its name. The caller passes each root pointer in
/// place of the field; arguments sharing a root (disjoint fields, per MVS aliasing) share one
/// root pointer, since WGSL rejects aliased pointer arguments.
// @sace-calls wgsl_fn_ident
// @sace-calls wgsl_type_of
// @sace-calls available_name
// @sace-calls register_wgsl_wrapper
pub(super) fn edit_wrapper(f: &mut WgslFn<'_, '_>, callee: &MirFunction, fields: &[(usize, String, String)]) -> Result<String, EmitError> {
    let name = wgsl_fn_ident(&callee.name);
    let mut stem = format!("sal_edit_{name}");
    let mut shape = Vec::with_capacity(fields.len());
    let (mut params, mut args) = (Vec::new(), Vec::new());
    let (mut copy_in, mut copy_out) = (String::new(), String::new());
    let mut roots: Vec<(&str, usize, String)> = Vec::new();
    let wrappers = &mut f.module.wrappers;
    for (idx, p) in callee.params.iter().enumerate() {
        let ty = wgsl_type_of(&p.ty)?;
        let arg = wrappers.available_name(&format!("sal_argument{idx}"));
        let Some((_, root, path)) = fields.iter().find(|field| field.0 == idx) else {
            params.push(if p.mode == ParamMode::Edit { format!("{arg}: ptr<function, {ty}>") } else { format!("{arg}: {ty}") });
            args.push(arg);
            continue;
        };
        let root_ty = f.locals.get(root.as_str()).ok_or_else(|| unsupported(TARGET, format!("`edit` of unknown `{root}`")))?;
        let mut root_ty = wgsl_type_of(root_ty)?;
        let shared = roots.iter().find(|r| r.0 == root.as_str()).map(|r| (r.1, r.2.clone()));
        let _ = write!(stem, "_{idx}_{}{root_ty}", root_ty.len());
        for field in path.split('.').skip(1) {
            let _ = write!(stem, "_{}{field}", field.len());
        }
        let temporary = wrappers.available_name(&format!("sal_field{idx}"));
        let pointer = shared.as_ref().map_or(arg.as_str(), |s| s.1.as_str());
        let _ = writeln!(copy_in, "    var {temporary}: {ty} = (*{pointer}){path};");
        let _ = writeln!(copy_out, "    (*{pointer}){path} = {temporary};");
        if let Some((first, _)) = shared {
            let _ = write!(stem, "_s{first}");
            root_ty = format!("@{first}");
        } else {
            params.push(format!("{arg}: ptr<function, {root_ty}>"));
            roots.push((root.as_str(), idx, arg.clone()));
        }
        args.push(format!("&{temporary}"));
        shape.push((idx, root_ty, path.clone()));
    }
    let call = format!("{name}({})", args.join(", "));
    let (ret, body) = if callee.ret == MirType::Unit {
        (String::new(), format!("{copy_in}    {call};\n{copy_out}"))
    } else {
        let ty = wgsl_type_of(&callee.ret)?;
        let result = wrappers.available_name("sal_result");
        (format!(" -> {ty}"), format!("{copy_in}    let {result}: {ty} = {call};\n{copy_out}    return {result};\n"))
    };
    let declaration = format!("({}){ret} {{\n{body}}}\n\n", params.join(", "));
    Ok(wrappers.register_wgsl_wrapper(WgslWrapperKey::Edit(callee.name.clone(), shape), &stem, ("fn ", &declaration)))
}

/// `sal_construct_<R>(args in source order) -> R`: arguments are evaluated left to right where
/// the constructor occurs; the parameters hold them until the struct is built in field order.
// @sace-calls wgsl_fn_ident
// @sace-calls wgsl_type_of
// @sace-calls available_name
// @sace-calls register_wgsl_wrapper
// @sace-calls glsl_decl
// @sace-calls glsl_fn_ident
pub(super) fn record_wrapper(f: &mut WgslFn<'_, '_>, record: &MirRecord, order: Vec<usize>) -> Result<String, EmitError> {
    let glsl = f.module.lang == GpuLang::Glsl;
    let wrappers = &mut f.module.wrappers;
    let mut params = Vec::with_capacity(order.len());
    let mut fields = vec![String::new(); record.fields.len()];
    for (index, &position) in order.iter().enumerate() {
        let name = wrappers.available_name(&format!("sal_argument{index}"));
        let field = record.fields.get(position).ok_or_else(|| unsupported(TARGET, format!("field #{position} of `{}`", record.name)))?;
        params.push(if glsl { glsl_decl(&field.ty, &name)? } else { format!("{name}: {}", wgsl_type_of(&field.ty)?) });
        if let Some(slot) = fields.get_mut(position) {
            *slot = name;
        }
    }
    if fields.iter().any(String::is_empty) {
        return Err(unsupported(TARGET, format!("duplicate field on `{}`", record.name)));
    }
    let callee = if glsl { glsl_fn_ident(&record.name) } else { wgsl_fn_ident(&record.name) };
    let ret = if glsl { String::new() } else { format!(" -> {callee}") };
    let declaration = format!("({}){ret} {{\n    return {callee}({});\n}}\n\n", params.join(", "), fields.join(", "));
    let head = if glsl { format!("{callee} ") } else { "fn ".to_string() };
    Ok(wrappers.register_wgsl_wrapper(WgslWrapperKey::Record(callee.clone(), order), &format!("sal_construct_{callee}"), (&head, &declaration)))
}

#[cfg(test)]
mod tests {
    use super::wgsl_ident;
    use crate::{EmitTarget, emit_module};
    use sal_core::{check_module, parse_module};

    #[test]
    fn wgsl_keywords_and_reserved_words_escape_consistently() {
        assert_eq!(wgsl_ident("add"), "add");
        assert_eq!(wgsl_ident("active"), "active");
        assert_eq!(wgsl_ident("sal_fault"), "sal_fault");
        for kw in [
            "alias", "break", "case", "const", "const_assert", "continue", "continuing",
            "default", "diagnostic", "discard", "else", "enable", "false", "fn", "for", "if",
            "let", "loop", "override", "requires", "return", "struct", "switch", "true", "var",
            "while", "bool", "i32", "u32", "f32", "f16", "vec2", "vec3", "vec4", "vec2f", "vec2i",
            "vec2u", "vec2h", "vec3f", "vec3i", "vec3u", "vec3h", "vec4f", "vec4i", "vec4u",
            "vec4h", "mat2x2", "mat2x3", "mat2x4", "mat3x2", "mat3x3", "mat3x4", "mat4x2",
            "mat4x3", "mat4x4", "mat2x2f", "mat3x3f", "mat4x4f", "mat2x2h", "mat4x4h", "array",
            "atomic", "ptr", "sampler", "sampler_comparison", "bitcast", "texture_1d",
            "texture_2d", "texture_2d_array", "texture_3d", "texture_cube", "texture_cube_array",
            "texture_multisampled_2d", "texture_storage_1d", "texture_storage_2d",
            "texture_storage_2d_array", "texture_storage_3d", "texture_depth_2d",
            "texture_depth_2d_array", "texture_depth_cube", "texture_depth_cube_array",
            "texture_depth_multisampled_2d", "texture_external",
        ] {
            assert_eq!(wgsl_ident(kw), format!("sal_{kw}"));
        }
        let sal_valid_kws = [
            "default", "switch", "register", "restrict", "auto", "signed", "unsigned", "volatile",
            "goto", "sizeof", "static", "const", "self", "trait", "pub", "ref", "move", "loop",
            "yield", "delete", "export", "import", "new", "void", "typeof", "object", "in", "is",
            "class", "var", "fn", "struct", "discard", "enable", "alias", "const_assert",
            "diagnostic", "override", "vec2", "vec3", "vec4", "vec2f", "vec3i", "vec4u", "mat4x4",
            "mat4x4f", "array", "atomic", "ptr", "sampler", "sampler_comparison", "f16", "f32",
            "i32", "u32", "bool", "texture_2d", "texture_storage_2d", "texture_depth_2d",
            "texture_external",
        ];
        for kw in sal_valid_kws {
            assert_eq!(wgsl_ident(kw), format!("sal_{kw}"));
            let src = format!(
                "record KwBox\n  {kw}: Int32\nend\n\
                 function bump(edit v: Int32) returns Int32\n  effects none\ndo\n\
                   v = v + 1\n  return v\nend\n\
                 function {kw}({kw}: Int32, boxIn: KwBox) returns Int32\n  effects none\ndo\n\
                   var loc: Int32 = {kw} + boxIn.{kw}\n  return loc\nend\n\
                 function callEntry(x: Int32) returns Int32\n  effects none\ndo\n\
                   var {kw}: KwBox = KwBox({kw}: x)\n\
                   let a: Int32 = bump(edit {kw}.{kw})\n\
                   return a + {kw}(x, {kw})\nend\n"
            );
            let parsed = parse_module(&src);
            assert!(parsed.is_ok(), "parse failed for `{kw}`");
            let Ok(module) = parsed else { continue };
            assert!(check_module(&module).is_ok(), "check failed for `{kw}`");
            let emitted = emit_module(&module, EmitTarget::Wgsl);
            assert!(emitted.is_ok(), "emit WGSL failed for `{kw}`");
            let Ok(wgsl) = emitted else { continue };
            let esc = format!("sal_{kw}");
            assert!(wgsl.contains(&format!("    {esc}: i32,")), "missing struct field `{esc}`:\n{wgsl}");
            assert!(wgsl.contains(&format!("fn {esc}({esc}: i32, boxIn: KwBox) -> i32")), "missing fn/param `{esc}`:\n{wgsl}");
            assert!(wgsl.contains(&format!("var {esc}: KwBox = KwBox(x);")), "missing local `{esc}`:\n{wgsl}");
            assert!(wgsl.contains(&format!("(*sal_argument0).{esc}")), "missing edit wrapper field `{esc}`:\n{wgsl}");
        }
    }

    #[test]
    fn wgsl_sequences_multi_call_and_edit_read_operands_left_to_right() {
        let src = "\
record Pair\n  a: Int32\n  b: Int32\nend\n\
function evalBump(edit ctr: Int32, d: Int32) returns Int32\n  effects none\ndo\n\
  ctr = ctr + d\n  return ctr\nend\n\
function prog15() returns Int32\n  effects none\ndo\n\
  var ctr: Int32 = 0\n\
  return evalBump(edit ctr, 10) + (evalBump(edit ctr, 20) * evalBump(edit ctr, 3))\nend\n\
function multiArg() returns Int32\n  effects none\ndo\n\
  var ctr: Int32 = 0\n\
  let a: Int32 = evalBump(edit ctr, 1) * 100 + evalBump(edit ctr, 2)\n\
  let b: Int32 = ctr + evalBump(edit ctr, 10)\n\
  let c: Int32 = evalBump(edit ctr, 5) + ctr\n\
  var other: Int32 = 0\n\
  let p: Pair = Pair(a: evalBump(edit ctr, 1), b: evalBump(edit other, 2))\n\
  return a + b + c + p.a + p.b\nend\n";
        let parsed = parse_module(src);
        assert!(parsed.is_ok(), "parse failed");
        let Ok(module) = parsed else { return };
        assert!(check_module(&module).is_ok());
        let emitted = emit_module(&module, EmitTarget::Wgsl);
        assert!(emitted.is_ok(), "emit WGSL failed");
        let Ok(wgsl) = emitted else { return };
        let p10 = wgsl.find("= evalBump(&ctr, 10);");
        let p20 = wgsl.find("= evalBump(&ctr, 20);");
        assert!(matches!((p10, p20), (Some(a), Some(b)) if a < b), "evalBump(10) must precede evalBump(20):\n{wgsl}");
        assert!(wgsl.contains("= evalBump(&ctr, 1);"), "first edit-call operand hoisted:\n{wgsl}");
        let (p1, p2) = (wgsl.find("evalBump(&ctr, 1)"), wgsl.find("evalBump(&ctr, 2)"));
        assert!(matches!((p1, p2), (Some(a), Some(b)) if a < b), "evalBump(1) must precede evalBump(2):\n{wgsl}");
        assert!(wgsl.contains("= ctr;\n"), "read before edit captured:\n{wgsl}");
        assert!(wgsl.contains("= evalBump(&ctr, 5);"), "edit before read hoisted:\n{wgsl}");
    }
}
