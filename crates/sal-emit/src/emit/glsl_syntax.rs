//! GLSL ES 3.00 spelling for the shared GPU (`SAL-MIR` -> WGSL / GLSL) printer: [`GpuLang`]
//! picks the dialect, and every dialect-specific token (identifiers, types, declarations,
//! literals, zero values, function heads) goes through it. GLSL identifiers that are keywords,
//! reserved words, builtin functions, `sal-web` stage globals, or that start with `_` / `gl_` /
//! `webgl_` / `sal_` (or contain `__`) are escaped injectively to `sal_esc<name with _ as _u>`,
//! so generated `sal_*` names never collide with user names.

use super::wgsl_check::wgsl_type_of;
use super::wgsl_edit::wgsl_ident;
use super::wgsl_expr::wgsl_zero_of;
use super::{TARGET, wgsl_fn_ident, wgsl_local_name};
use crate::emit::mir_common::{MirNode, mir_ident_mangle, walk_block};
use crate::emit::{EmitError, unsupported};
use sal_core::ast::ParamMode;
use sal_core::numeric::IntWidth;
use sal_mir::mir::{MirFunction, MirModule, MirStmt, MirType};
use std::collections::BTreeSet;

/// The shading language one GPU emission prints.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum GpuLang {
    Wgsl,
    Glsl,
}

/// GLSL ES 3.00 keywords, reserved words, builtin types and functions, and the `sal-web`
/// stage globals (`u_meta`, `a_vert`, ...) a user name must never shadow.
const GLSL_RESERVED: &[&str] = &[
    "const", "uniform", "layout", "centroid", "flat", "smooth", "break", "continue", "do", "for", "while", "switch",
    "case", "default", "if", "else", "in", "out", "inout", "float", "int", "void", "bool", "true", "false",
    "invariant", "discard", "return", "struct", "uint", "lowp", "mediump", "highp", "precision", "mat2", "mat3",
    "mat4", "mat2x2", "mat2x3", "mat2x4", "mat3x2", "mat3x3", "mat3x4", "mat4x2", "mat4x3", "mat4x4", "vec2",
    "vec3", "vec4", "ivec2", "ivec3", "ivec4", "bvec2", "bvec3", "bvec4", "uvec2", "uvec3", "uvec4", "sampler2D",
    "sampler3D", "samplerCube", "sampler2DShadow", "samplerCubeShadow", "sampler2DArray", "sampler2DArrayShadow",
    "isampler2D", "isampler3D", "isamplerCube", "isampler2DArray", "usampler2D", "usampler3D", "usamplerCube",
    "usampler2DArray", "attribute", "varying", "coherent", "volatile", "restrict", "readonly", "writeonly",
    "resource", "atomic_uint", "noperspective", "patch", "sample", "subroutine", "common", "partition", "active",
    "asm", "class", "union", "enum", "typedef", "template", "this", "goto", "inline", "noinline", "public",
    "static", "extern", "external", "interface", "long", "short", "double", "half", "fixed", "unsigned", "superp",
    "input", "output", "hvec2", "hvec3", "hvec4", "dvec2", "dvec3", "dvec4", "fvec2", "fvec3", "fvec4",
    "sampler3DRect", "filter", "sizeof", "cast", "namespace", "using", "buffer", "shared", "precise",
    "radians", "degrees", "sin", "cos", "tan", "asin", "acos", "atan", "sinh", "cosh", "tanh", "asinh", "acosh",
    "atanh", "pow", "exp", "log", "exp2", "log2", "sqrt", "inversesqrt", "abs", "sign", "floor", "trunc", "round",
    "roundEven", "ceil", "fract", "mod", "modf", "min", "max", "clamp", "mix", "step", "smoothstep", "isnan",
    "isinf", "floatBitsToInt", "floatBitsToUint", "intBitsToFloat", "uintBitsToFloat", "packSnorm2x16",
    "unpackSnorm2x16", "packUnorm2x16", "unpackUnorm2x16", "packHalf2x16", "unpackHalf2x16", "length",
    "distance", "dot", "cross", "normalize", "faceforward", "reflect", "refract", "matrixCompMult",
    "outerProduct", "transpose", "determinant", "inverse", "lessThan", "lessThanEqual", "greaterThan",
    "greaterThanEqual", "equal", "notEqual", "any", "all", "not", "textureSize", "texture", "textureProj",
    "textureLod", "textureOffset", "texelFetch", "texelFetchOffset", "textureProjOffset", "textureLodOffset",
    "textureProjLod", "textureProjLodOffset", "textureGrad", "textureGradOffset", "textureProjGrad",
    "textureProjGradOffset", "dFdx", "dFdy", "fwidth", "texture2D", "texture2DLod", "texture2DProj", "textureCube",
    "main", "u_meta", "u_ctrl", "u_params", "u_view", "a_vert", "a_pos", "v_uv",
];

/// GLSL spelling of a SAL identifier (see the module docs for the escape).
pub(super) fn glsl_ident(name: &str) -> String {
    let escape = GLSL_RESERVED.contains(&name)
        || name.starts_with('_')
        || name.starts_with("gl_")
        || name.starts_with("webgl_")
        || name.starts_with("sal_")
        || name.contains("__");
    if escape { format!("sal_esc{}", name.replace('_', "_u")) } else { name.to_string() }
}

/// GLSL identifier of a function or struct (qualified names mangled first).
// @sace-calls mir_ident_mangle
// @sace-calls glsl_ident
pub(super) fn glsl_fn_ident(name: &str) -> String {
    glsl_ident(&mir_ident_mangle(name))
}

/// GLSL name of a user local, mirroring `wgsl_local_name` (`None` for `$` temporaries).
// @sace-calls glsl_ident
fn glsl_local_name(name: &str) -> Option<String> {
    if name.starts_with('$') {
        return None;
    }
    let (base, n) = name.rsplit_once('.').map_or((name, None), |(b, n)| (b, Some(n)));
    Some(match (base, n) {
        ("old", n) => format!("sal_old_{}", n.unwrap_or("0")),
        ("result", None) => "sal_res".to_string(),
        ("result", Some(n)) => format!("sal_res_{n}"),
        (b, None) => glsl_ident(b),
        (b, Some(n)) => format!("{}_sal{n}", glsl_ident(b)),
    })
}

/// GLSL type of a value: `int` / `uint` / `float` / `bool`, structs, and `T[N]` arrays of
/// non-array elements (GLSL ES 3.00 has no arrays of arrays).
// @sace-calls wgsl_type_of
// @sace-calls glsl_fn_ident
pub(super) fn glsl_type_of(ty: &MirType) -> Result<String, EmitError> {
    match ty {
        MirType::Int(IntWidth::Int32) => Ok("int".into()),
        MirType::Int(IntWidth::UInt32) => Ok("uint".into()),
        MirType::Float32 => Ok("float".into()),
        MirType::Bool => Ok("bool".into()),
        MirType::Record(n) => Ok(glsl_fn_ident(n)),
        MirType::Array(elem, _) if matches!(**elem, MirType::Array(..)) => Err(unsupported(TARGET, "nested Array (GLSL ES 3.00 has no arrays of arrays)")),
        MirType::Array(elem, n) => {
            wgsl_type_of(ty)?;
            Ok(format!("{}[{n}]", glsl_type_of(elem)?))
        }
        other => wgsl_type_of(other),
    }
}

/// `T name` / `T name[N]` (the postfix array form is valid in every GLSL declaration position).
// @sace-calls glsl_type_of
pub(super) fn glsl_decl(ty: &MirType, name: &str) -> Result<String, EmitError> {
    match ty {
        MirType::Array(elem, n) => {
            glsl_type_of(ty)?;
            Ok(format!("{} {name}[{n}]", glsl_type_of(elem)?))
        }
        other => Ok(format!("{} {name}", glsl_type_of(other)?)),
    }
}

/// The all-zero value of `ty` as a GLSL constructor expression.
// @sace-calls glsl_type_of
fn glsl_zero_of(mir: &MirModule, ty: &MirType) -> Result<String, EmitError> {
    match ty {
        MirType::Int(IntWidth::Int32) => Ok("0".into()),
        MirType::Int(IntWidth::UInt32) => Ok("0u".into()),
        MirType::Float32 => Ok("0.0".into()),
        MirType::Bool => Ok("false".into()),
        MirType::Record(n) => {
            let record = mir.records.get(n).ok_or_else(|| unsupported(TARGET, format!("unknown record `{n}`")))?;
            let fields = record.fields.iter().map(|f| glsl_zero_of(mir, &f.ty)).collect::<Result<Vec<_>, _>>()?;
            Ok(format!("{}({})", glsl_type_of(ty)?, fields.join(", ")))
        }
        MirType::Array(elem, n) => {
            let zero = glsl_zero_of(mir, elem)?;
            Ok(format!("{}({})", glsl_type_of(ty)?, vec![zero; *n].join(", ")))
        }
        other => Err(unsupported(TARGET, format!("zero value of `{other:?}`"))),
    }
}

/// GLSL integer literal; `i32::MIN` has no direct spelling, so it is `(-2147483647 - 1)`.
pub(super) fn glsl_int_lit(n: i128, ty: &MirType) -> Option<String> {
    match ty {
        MirType::Int(IntWidth::Int32) if n == i128::from(i32::MIN) => Some("(-2147483647 - 1)".into()),
        MirType::Int(IntWidth::Int32) if IntWidth::Int32.in_range(n) => Some(n.to_string()),
        MirType::Int(IntWidth::UInt32) if IntWidth::UInt32.in_range(n) => Some(format!("{n}u")),
        _ => None,
    }
}

/// A finite GLSL `float` literal (always with a `.`); NaN / infinities through `uintBitsToFloat`.
#[allow(clippy::cast_possible_truncation)] // `SAL-MIR` already rounded `Float32` literals to f32.
pub(super) fn glsl_float_lit(v: f64) -> String {
    let x = v as f32;
    if x.is_nan() {
        return "uintBitsToFloat(0x7fc00000u)".into();
    }
    if x.is_infinite() {
        return if x.is_sign_positive() { "uintBitsToFloat(0x7f800000u)" } else { "uintBitsToFloat(0xff800000u)" }.into();
    }
    let text = x.to_string();
    if text.contains('.') { text } else { format!("{text}.0") }
}

/// `R name(T a, inout U b) {` for `func`.
// @sace-calls glsl_type_of
// @sace-calls glsl_local_name
// @sace-calls glsl_decl
// @sace-calls glsl_fn_ident
pub(super) fn glsl_fn_head(func: &MirFunction) -> Result<String, EmitError> {
    let ret = if func.ret == MirType::Unit { "void".to_string() } else { glsl_type_of(&func.ret)? };
    let mut params = Vec::with_capacity(func.params.len());
    for p in &func.params {
        let name = glsl_local_name(&p.name).ok_or_else(|| unsupported(TARGET, format!("parameter `{}`", p.name)))?;
        let decl = glsl_decl(&p.ty, &name)?;
        params.push(if p.mode == ParamMode::Edit { format!("inout {decl}") } else { decl });
    }
    Ok(format!("{ret} {}({}) {{\n", glsl_fn_ident(&func.name), params.join(", ")))
}

/// Every GLSL name a user declaration of `mir` occupies (wrappers and temporaries avoid them).
// @sace-calls glsl_fn_ident
// @sace-calls glsl_local_name
// @sace-calls walk_block
pub(super) fn glsl_occupied_names(mir: &MirModule) -> BTreeSet<String> {
    let mut out: BTreeSet<String> = mir.functions.iter().map(|f| glsl_fn_ident(&f.name)).collect();
    out.extend(mir.records.keys().map(|n| glsl_fn_ident(n)));
    for f in &mir.functions {
        out.extend(f.params.iter().filter_map(|p| glsl_local_name(&p.name)));
        walk_block(&f.body, &mut |node| {
            if let MirNode::Stmt(MirStmt::Let { name, .. } | MirStmt::ForRange { var: name, .. }) = node {
                out.extend(glsl_local_name(name));
            }
        });
    }
    out
}

impl GpuLang {
    /// Field / local identifier.
    // @sace-calls wgsl_ident
    // @sace-calls glsl_ident
    pub(super) fn ident(self, name: &str) -> String {
        match self {
            Self::Wgsl => wgsl_ident(name),
            Self::Glsl => glsl_ident(name),
        }
    }

    /// Function / struct identifier.
    // @sace-calls wgsl_fn_ident
    // @sace-calls glsl_fn_ident
    pub(super) fn fn_ident(self, name: &str) -> String {
        match self {
            Self::Wgsl => wgsl_fn_ident(name),
            Self::Glsl => glsl_fn_ident(name),
        }
    }

    /// Name of a user local (`None` for `$` temporaries).
    // @sace-calls wgsl_local_name
    // @sace-calls glsl_local_name
    pub(super) fn local_name(self, name: &str) -> Option<String> {
        match self {
            Self::Wgsl => wgsl_local_name(name),
            Self::Glsl => glsl_local_name(name),
        }
    }

    /// Type spelling (constructor / return position).
    // @sace-calls wgsl_type_of
    // @sace-calls glsl_type_of
    pub(super) fn ty(self, ty: &MirType) -> Result<String, EmitError> {
        match self {
            Self::Wgsl => wgsl_type_of(ty),
            Self::Glsl => glsl_type_of(ty),
        }
    }

    /// Declaration head: WGSL `var name: T` / `let name: T`, GLSL `T name` / `T name[N]`.
    // @sace-calls wgsl_type_of
    // @sace-calls glsl_decl
    pub(super) fn decl(self, mutable: bool, name: &str, ty: &MirType) -> Result<String, EmitError> {
        match self {
            Self::Wgsl => Ok(format!("{} {name}: {}", if mutable { "var" } else { "let" }, wgsl_type_of(ty)?)),
            Self::Glsl => glsl_decl(ty, name),
        }
    }

    /// The all-zero value of `ty` (a faulting function's return value, `Zero` expressions).
    // @sace-calls wgsl_zero_of
    // @sace-calls glsl_zero_of
    pub(super) fn zero(self, mir: &MirModule, ty: &MirType) -> Result<String, EmitError> {
        match self {
            Self::Wgsl => wgsl_zero_of(ty),
            Self::Glsl => glsl_zero_of(mir, ty),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{glsl_float_lit, glsl_ident, glsl_int_lit};
    use sal_core::numeric::IntWidth;
    use sal_mir::mir::MirType;

    #[test]
    fn glsl_escape_is_injective_and_never_double_underscores() {
        assert_eq!(glsl_ident("speed"), "speed");
        assert_eq!(glsl_ident("in"), "sal_escin");
        assert_eq!(glsl_ident("sin"), "sal_escsin");
        assert_eq!(glsl_ident("u_meta"), "sal_escu_umeta");
        assert_eq!(glsl_ident("main"), "sal_escmain");
        assert_eq!(glsl_ident("__sal_eq_P"), "sal_esc_u_usal_ueq_uP");
        assert_eq!(glsl_ident("sal_fault"), "sal_escsal_ufault");
        assert_eq!(glsl_ident("gl_Position"), "sal_escgl_uPosition");
        let names = ["a_b", "a__b", "sal_esc", "sal_escx", "_x", "x", "in", "sal_escin"];
        let out: std::collections::BTreeSet<String> = names.iter().map(|n| glsl_ident(n)).collect();
        assert_eq!(out.len(), names.len());
        assert!(out.iter().all(|n| !n.contains("__")));
    }

    #[test]
    fn glsl_literals_cover_edge_values() {
        assert_eq!(glsl_int_lit(i128::from(i32::MIN), &MirType::Int(IntWidth::Int32)).as_deref(), Some("(-2147483647 - 1)"));
        assert_eq!(glsl_int_lit(7, &MirType::Int(IntWidth::UInt32)).as_deref(), Some("7u"));
        assert_eq!(glsl_int_lit(1 << 40, &MirType::Int(IntWidth::Int32)), None);
        assert_eq!(glsl_float_lit(2.0), "2.0");
        assert_eq!(glsl_float_lit(f64::NAN), "uintBitsToFloat(0x7fc00000u)");
        assert_eq!(glsl_float_lit(f64::NEG_INFINITY), "uintBitsToFloat(0xff800000u)");
    }
}
