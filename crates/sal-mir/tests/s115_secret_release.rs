//! Neon Sign-Off Audit 1 (P0-2, P1-1): the native scope-exit release pass on secret aggregates.
//!
//! * P0-2: a release `match` payload binding (`$rb.N`) is a stack copy of its variant field
//!   (40 bytes of `Vault`, 32 of them the plaintext seed): it is scrubbed by its own `Drop`, and
//!   `verify_mir_native` checks it like every other secret local.
//! * P1-1: `let mut r = mk(); r = mk()` scrubs two values of `r` (two `$sec` copies). Each one is
//!   released and scrubbed: a `lone` local's old value right at the overwrite (also once per loop
//!   iteration), an aliased local's every saved value at the exits of its block, and a copy
//!   saved inside a loop body is scrubbed before `break` / `continue` leave it.

use sal_mir::lower_module_to_mir;
use sal_mir::mir::own_pass::{RELEASE_SYMBOL, apply_direct_ownership, insert_scope_releases};
use sal_mir::mir::{MirExpr, MirExprKind, MirFunction, MirModule, MirStmt, verify_mir_native};

const TYPES: &str = "record Vault
  tag: Bytes
  seed: Secret<Array<UInt8, 32>>
end
record KeyPair
  publicKey: Bytes
  secretKey: Secret<Bytes>
end
function mkVault(x: Int) returns Result<Vault, Int> effects [alloc]
  let mut t = bytesNew()
  bytesPush(t, 1)
  return Ok(Vault(tag: t, seed: secret([x as UInt8; 32])))
end
function mkPair(x: Int) returns Result<KeyPair, Int> effects [alloc]
  let mut a = bytesNew()
  bytesPush(a, 1)
  let mut b = bytesNew()
  bytesPush(b, 167)
  return Ok(KeyPair(publicKey: a, secretKey: secret(b)))
end
function useVault(x: Int, n: Int) returns Int effects [alloc]
  match mkVault(x)
    case Ok(v)
      return n + 1
    case Err(e)
      return e
  end
end
";

/// The overwrite shapes, over `MK` (`mkVault` / `mkPair`); each takes `(x, n)`.
const SHAPES: &str = "function reassignMK(x: Int, n: Int) returns Int effects [alloc]
  let mut r = MK(x)
  r = MK(x)
  return 1
end
function loopMK(x: Int, n: Int) returns Int effects [alloc]
  let mut r = MK(x)
  let mut i = 0
  while i < n
    r = MK(x)
    i = i + 1
  end
  return i
end
function breakMK(x: Int, n: Int) returns Int effects [alloc]
  let mut r = MK(x)
  let mut i = 0
  while i < 2
    r = MK(x)
    break
  end
  return 2
end
function continueMK(x: Int, n: Int) returns Int effects [alloc]
  let mut r = MK(x)
  let mut i = 0
  while i < 3
    i = i + 1
    r = MK(x)
    continue
  end
  return i
end
function earlyMK(x: Int, n: Int) returns Int effects [alloc]
  let mut r = MK(x)
  if n > 0
    r = MK(x)
    return 4
  end
  return 5
end
function aliasMK(x: Int, n: Int) returns Int effects [alloc]
  let mut r = MK(x)
  r = MK(x)
  return match r
    case Ok(v)
      6
    case Err(e)
      e
  end
end
";

/// `TYPES` plus [`SHAPES`] over both constructors (`reassignVault`, `reassignPair`, ...).
fn source() -> String {
    let mut src = TYPES.to_string();
    for (mk, suffix) in [("mkVault", "Vault"), ("mkPair", "Pair")] {
        src.push_str(&SHAPES.replace("MK(x)", &format!("{mk}(x)")).replace("MK", suffix));
    }
    src
}

// @sace-calls source
// @sace-calls check_sal
/// The native MIR of [`source`]: lowered, direct ownership, scope releases, `verify_mir_native`.
fn native() -> MirModule {
    let module = common::check_sal(&source());
    let mut mir = lower_module_to_mir(&module, None).unwrap_or_else(|e| panic!("lower: {e}"));
    apply_direct_ownership(&mut mir).unwrap_or_else(|e| panic!("ownership: {e}"));
    insert_scope_releases(&mut mir);
    verify_mir_native(&mir).unwrap_or_else(|e| panic!("verify_mir_native: {e}"));
    mir
}

fn function<'m>(mir: &'m MirModule, name: &str) -> &'m MirFunction {
    mir.functions.iter().find(|f| f.name == name).unwrap_or_else(|| panic!("missing `{name}`"))
}

fn stmts(body: &[MirStmt]) -> Vec<&MirStmt> {
    let mut out = Vec::new();
    sal_mir::debug_map::for_each_stmt(body, &mut |_, s| out.push(s));
    out
}

/// `true` for a `sal_rt_handle_release` statement.
fn is_release(s: &MirStmt) -> bool {
    matches!(s, MirStmt::Expr(MirExpr { kind: MirExprKind::Runtime { symbol, .. }, .. }) if symbol == RELEASE_SYMBOL)
}

// @sace-calls stmts
/// Names of the `Let`s and of the whole-local `Drop`s of `f` whose name starts with `prefix`.
fn lets_and_drops(f: &MirFunction, prefix: &str) -> (Vec<String>, Vec<String>) {
    let all = stmts(&f.body);
    let lets = all.iter().filter_map(|s| match s {
        MirStmt::Let { name, .. } if name.starts_with(prefix) => Some(name.clone()),
        _ => None,
    });
    let drops = all.iter().filter_map(|s| match s {
        MirStmt::Drop(p) if p.fields.is_empty() && p.local.starts_with(prefix) => Some(p.local.clone()),
        _ => None,
    });
    (lets.collect(), drops.collect())
}

// @sace-calls stmts
/// The release `match` payload bindings of `f` (`$rb.N`).
fn release_bindings(f: &MirFunction) -> Vec<String> {
    let mut out = Vec::new();
    for s in stmts(&f.body) {
        if let MirStmt::Match { arms, .. } = s {
            for arm in arms {
                if let sal_mir::mir::MirPattern::Variant { bindings, .. } = &arm.pattern {
                    out.extend(bindings.iter().filter(|b| b.local.starts_with("$rb.")).map(|b| b.local.clone()));
                }
            }
        }
    }
    out
}

// @sace-calls native
// @sace-calls function
// @sace-calls release_bindings
// @sace-calls lets_and_drops
/// P0-2: every `Vault` / `KeyPair` payload binding of a release `match` is scrubbed.
#[test]
fn p0_2_release_payload_bindings_are_scrubbed() {
    let mir = native();
    for name in ["useVault", "reassignVault", "aliasVault", "reassignPair", "aliasPair", "loopVault", "earlyPair"] {
        let f = function(&mir, name);
        let bound = release_bindings(f);
        let (_, dropped) = lets_and_drops(f, "$rb.");
        assert!(!bound.is_empty(), "{name}: a release `match` binds the payload");
        for b in &bound {
            assert!(dropped.contains(b), "{name}: `{b}` is never scrubbed: {dropped:?}");
        }
    }
}

// @sace-calls native
// @sace-calls function
// @sace-calls lets_and_drops
// @sace-calls stmts
// @sace-calls is_release
/// P1-1: every `$sec` copy is scrubbed, an overwrite releases the old value before the new one
/// is stored (in a loop body too), and an aliased local releases both saved values.
#[test]
fn p1_1_every_overwritten_value_is_released_and_scrubbed() {
    let mir = native();
    for suffix in ["Vault", "Pair"] {
        for shape in ["reassign", "loop", "break", "continue", "early", "alias"] {
            let name = format!("{shape}{suffix}");
            let f = function(&mir, &name);
            let (lets, drops) = lets_and_drops(f, "$sec.");
            assert!(lets.len() >= 2, "{name}: both values of `r` are copied before their scrubs: {lets:?}");
            for copy in &lets {
                assert!(drops.contains(copy), "{name}: `{copy}` is never scrubbed: {drops:?}");
            }
        }
        let reassign = stmts(&function(&mir, &format!("reassign{suffix}")).body);
        let store = reassign.iter().position(|s| matches!(s, MirStmt::Assign { place, .. } if place.local == "r")).unwrap_or_else(|| panic!("reassign{suffix}: no store"));
        assert!(reassign[..store].iter().any(|s| is_release(s)), "reassign{suffix}: the old value is released before the store");
        let looped = function(&mir, &format!("loop{suffix}"));
        let body = looped.body.iter().find_map(|s| if let MirStmt::While { body, .. } = s { Some(stmts(body)) } else { None }).unwrap_or_default();
        assert!(body.iter().any(|s| is_release(s)), "loop{suffix}: each iteration releases the overwritten value");
        let alias = function(&mir, &format!("alias{suffix}"));
        let ret = alias.body.iter().rposition(|s| matches!(s, MirStmt::Return(_))).unwrap_or(0);
        let tail: Vec<String> = alias.body[..ret].iter().rev().take_while(|s| !matches!(s, MirStmt::Assign { .. })).filter_map(|s| match s {
            MirStmt::Match { scrutinee: MirExpr { kind: MirExprKind::Local(n), .. }, .. } if n.starts_with("$sec.") => Some(n.clone()),
            _ => None,
        }).collect();
        assert!(tail.len() >= 2, "alias{suffix}: both saved values of `r` are released at `return`: {tail:?}");
    }
}

mod common;
