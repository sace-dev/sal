//! Phase 1.1.2 zero-copy `Slice<T>` views over fixed-size arrays for the C11, Rust, Swift,
//! Kotlin and JavaScript emitters (WGSL / Structured Text reject views in [`super::p112::gate`]).
//!
//! Each target maps a view onto its native borrowed range, and every operation is bounds
//! checked exactly like the native backends (`subSlice` traps unless `0 <= lo <= hi <= len`,
//! `sliceGet` traps unless `0 <= i < len`):
//! * C11: a per-element `struct { const T *base; int64_t len; }` with inline helpers;
//! * Rust: `&[T]`; Swift: `ArraySlice<T>` (indices offset by `startIndex`);
//! * Kotlin: the `List<T>` view of `Array.asList()` / `subList`;
//! * JavaScript: `{ b, o, n }` (backing array, offset, length).

#![forbid(unsafe_code)]

use super::EmitError;
use super::common::unsupported;
use sal_core::ast::Expr;

/// The slice builtins every view-capable emitter lowers.
pub(super) const VIEW_CALLS: [&str; 4] = ["asSlice", "subSlice", "sliceGet", "sliceLength"];

/// Fails closed unless `asSlice` borrows a variable or field (`x`, `x.a`), exactly the operands
/// the checker admits: a view over an rvalue array would dangle once its C11 compound literal's
/// block ends, or drop a Rust temporary while borrowed (`E0716`) when assigned inside a branch.
pub(super) fn require_view_place(target: &'static str, array: &Expr) -> Result<(), EmitError> {
    if array.root_var().is_some() {
        return Ok(());
    }
    Err(unsupported(target, "`asSlice` over a temporary array (bind it with `let` and borrow the variable)"))
}

/// Rust view helpers (they diverge through the emitted `sal_trap`).
pub(super) const RUST_VIEWS: &str = "fn sal_slice_sub<T>(s: &[T], lo: i64, hi: i64) -> &[T] {\n\
    match (<usize as std::convert::TryFrom<i64>>::try_from(lo), <usize as std::convert::TryFrom<i64>>::try_from(hi)) {\n\
        (Ok(l), Ok(h)) if l <= h && h <= s.len() => &s[l..h],\n\
        _ => sal_trap(\"sal: subSlice bounds out of range\"),\n\
    }\n}\n\
#[allow(dead_code)] fn sal_slice_sub_mut<T>(s: &mut [T], lo: i64, hi: i64) -> &mut [T] {\n\
    match (<usize as std::convert::TryFrom<i64>>::try_from(lo), <usize as std::convert::TryFrom<i64>>::try_from(hi)) {\n\
        (Ok(l), Ok(h)) if l <= h && h <= s.len() => &mut s[l..h],\n\
        _ => sal_trap(\"sal: subSlice bounds out of range\"),\n\
    }\n}\n\
fn sal_slice_get<T: Clone>(s: &[T], i: i64) -> T {\n\
    match <usize as std::convert::TryFrom<i64>>::try_from(i).ok().and_then(|k| s.get(k)) {\n\
        Some(v) => v.clone(),\n\
        None => sal_trap(\"sal: slice index out of bounds\"),\n\
    }\n}\n";

const SWIFT_VIEWS: &str = "\nfunc salSubSlice<T>(_ s: ArraySlice<T>, _ lo: Int64, _ hi: Int64) -> ArraySlice<T> {\n\
    guard lo >= 0, lo <= hi, hi <= Int64(s.count) else { fatalError(\"SAL subSlice bounds out of range\") }\n\
    return s[(s.startIndex + Int(lo))..<(s.startIndex + Int(hi))]\n}\n\n\
func salSliceGet<T>(_ s: ArraySlice<T>, _ i: Int64) -> T {\n\
    guard i >= 0, i < Int64(s.count) else { fatalError(\"SAL slice index out of bounds\") }\n\
    return s[s.startIndex + Int(i)]\n}\n";

const KOTLIN_VIEWS: &str = "\nfun <T> salSubSlice(s: List<T>, lo: Long, hi: Long): List<T> {\n\
    if (lo < 0L || hi < lo || hi > s.size.toLong()) throw IndexOutOfBoundsException(\"SAL subSlice bounds out of range\")\n\
    return s.subList(lo.toInt(), hi.toInt())\n}\n\n\
fun <T> salSliceGet(s: List<T>, i: Long): T {\n\
    if (i < 0L || i >= s.size.toLong()) throw IndexOutOfBoundsException(\"SAL slice index out of bounds\")\n\
    return s[i.toInt()]\n}\n";

const JS_VIEWS: &str = "\nfunction salSlice(b) { return { b, o: 0, n: b.length }; }\n\
function salSubSlice(s, lo, hi) {\n\
  const l = Number(lo), h = Number(hi);\n\
  if (!(l >= 0 && l <= h && h <= s.n)) throw new RangeError('SAL subSlice bounds out of range');\n\
  return { b: s.b, o: s.o + l, n: h - l };\n}\n\
function salSliceGet(s, i) {\n\
  const k = Number(i);\n\
  if (!(k >= 0 && k < s.n)) throw new RangeError('SAL slice index out of bounds');\n\
  return s.b[s.o + k];\n}\n\
function salUtf8(s) { return new TextEncoder().encode(s); }\n";

/// `code` plus the Swift / Kotlin / JavaScript view helpers when `uses` (C11 and Rust register
/// theirs with their own helper sets).
pub(super) fn attach_view_helpers(target: &str, code: String, uses: bool) -> String {
    let helpers = match target {
        "swift" => SWIFT_VIEWS,
        "kotlin" => KOTLIN_VIEWS,
        "js" => JS_VIEWS,
        _ => "",
    };
    if uses { code + helpers } else { code }
}

/// The native view type over `elem` (already rendered for `target`).
pub(super) fn view_type(target: &str, elem: &str) -> String {
    match target {
        "rust" => format!("&[{elem}]"),
        "swift" => format!("ArraySlice<{elem}>"),
        "kotlin" => format!("List<{elem}>"),
        _ => elem.to_string(),
    }
}

/// A view builtin over rendered operands (`ops`: the array for `asSlice`, else the view then
/// its integer operands); C11 names its per-element helpers after `c_slice`.
pub(super) fn render_view(target: &str, callee: &str, ops: &[String], c_slice: &str, len: usize) -> Option<String> {
    let wide = |x: &String| match target {
        "rust" => format!("(({x}) as i64)"),
        "swift" => format!("Int64({x})"),
        "kotlin" => format!("({x}).toLong()"),
        "c" => format!("(int64_t)({x})"),
        _ => x.clone(),
    };
    let (sub, get) = match target {
        "rust" => ("sal_slice_sub".to_string(), "sal_slice_get".to_string()),
        "c" => (format!("{c_slice}_sub"), format!("{c_slice}_get")),
        _ => ("salSubSlice".to_string(), "salSliceGet".to_string()),
    };
    Some(match (callee, ops) {
        ("asSlice", [a]) => match target {
            "rust" => format!("&({a})[..]"),
            "swift" => format!("({a})[...]"),
            "kotlin" => format!("({a}).asList()"),
            "c" => format!("(({c_slice}){{ ({a}), {len} }})"),
            _ => format!("salSlice({a})"),
        },
        ("subSlice", [s, lo, hi]) => format!("{sub}({s}, {}, {})", wide(lo), wide(hi)),
        ("sliceGet", [s, i]) => format!("{get}({s}, {})", wide(i)),
        ("sliceLength", [s]) => match target {
            "rust" => format!("(({s}).len() as i64)"),
            "swift" => format!("Int64(({s}).count)"),
            "kotlin" => format!("({s}).size.toLong()"),
            "c" => format!("(({s}).len)"),
            _ => format!("BigInt(({s}).n)"),
        },
        _ => return None,
    })
}

/// Rejects `asSlice` over a temporary array when the slice escapes into a `let`, assignment,
/// `return`, or branch result (while allowing non-escaping call arguments that `SAL-MIR`
/// spills into a local backing array).
// @sace-calls require_view_place
pub(super) fn check_escaping_temp_views(target: &'static str, stmts: &[sal_core::ast::Stmt]) -> Result<(), EmitError> {
    fn check_val(target: &'static str, e: &Expr) -> Result<(), EmitError> {
        match e {
            Expr::Call { callee, args, .. } if callee == "asSlice" => {
                if let Some(a) = args.first() {
                    require_view_place(target, &a.expr)?;
                }
                Ok(())
            }
            Expr::Call { callee, args, .. } if callee == "subSlice" => {
                if let Some(s) = args.first() {
                    check_val(target, &s.expr)?;
                }
                Ok(())
            }
            Expr::If { then_body, else_body, .. } => {
                check_tail(target, then_body)?;
                check_tail(target, else_body)
            }
            Expr::Match { arms, .. } => arms.iter().try_for_each(|a| check_tail(target, &a.body)),
            _ => Ok(()),
        }
    }
    fn check_tail(target: &'static str, body: &[sal_core::ast::Stmt]) -> Result<(), EmitError> {
        check_escaping_temp_views(target, body)?;
        if let Some(sal_core::ast::Stmt::Expr { expr, .. }) = body.last() {
            check_val(target, expr)?;
        }
        Ok(())
    }
    for s in stmts {
        match s {
            sal_core::ast::Stmt::Let { value, .. } | sal_core::ast::Stmt::Assign { value, .. } => check_val(target, value)?,
            sal_core::ast::Stmt::Return { value: Some(v), .. } => check_val(target, v)?,
            sal_core::ast::Stmt::If { then_body, else_body, .. } => {
                check_escaping_temp_views(target, then_body)?;
                check_escaping_temp_views(target, else_body)?;
            }
            sal_core::ast::Stmt::While { body, .. } | sal_core::ast::Stmt::ForRange { body, .. } => check_escaping_temp_views(target, body)?,
            sal_core::ast::Stmt::Match { arms, .. } => arms.iter().try_for_each(|a| check_escaping_temp_views(target, &a.body))?,
            sal_core::ast::Stmt::Defer { body, .. } => check_escaping_temp_views(target, body)?,
            _ => {}
        }
    }
    Ok(())
}
