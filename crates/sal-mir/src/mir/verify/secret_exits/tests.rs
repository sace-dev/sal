//! `Secret<T>` lowering and exit-path tests: `Secret<T>` lowers to the representation of `T`
//! with its qualifiers recorded, every owned secret binding is dropped on each exit, and
//! `verify_mir` rejects a missing scrub or a scrub gap.

use crate::mir::secret_scrub::{FnSecrets, SecretQual, drop_scrub, type_holds_secret};
use crate::mir::{
    MirDecFrame, MirError, MirExpr, MirExprKind, MirFunction, MirModule, MirPlace, MirStmt, MirType, lower_module_to_mir,
    verify_mir,
};
use sal_core::numeric::IntWidth;
use sal_core::parse_module;

const U64: MirType = MirType::Int(IntWidth::UInt64);

/// `Secret<T>` over a plain `T`.
fn sec() -> SecretQual {
    SecretQual::Secret(Box::new(SecretQual::Plain))
}

// @sace-calls lower_module_to_mir
fn lower(src: &str) -> Result<MirModule, String> {
    let module = parse_module(src).map_err(|e| e.to_string())?;
    lower_module_to_mir(&module, None).map_err(|e| e.to_string())
}

fn function<'m>(mir: &'m MirModule, name: &str) -> Result<&'m MirFunction, String> {
    mir.function(name).ok_or_else(|| format!("missing `{name}`"))
}

/// Every whole-local `Drop` in `body` (nested bodies included), in order.
fn drops(body: &[MirStmt], out: &mut Vec<String>) {
    crate::mir::refs::for_each_stmt(body, &mut |stmt| {
        if let MirStmt::Drop(place) = stmt
            && place.fields.is_empty()
        {
            out.push(place.local.clone());
        }
    });
}

// @sace-calls drops
/// Whole-local `Drop`s of `local` anywhere in `f`.
fn drop_count(f: &MirFunction, local: &str) -> usize {
    let mut out = Vec::new();
    drops(&f.body, &mut out);
    out.iter().filter(|n| n.as_str() == local).count()
}

const SRC: &str = "unit Key: Secret<UInt64>
record Cred
  key: Secret<UInt64>
  tag: Int
end
choice Packet
  Open(v: Int)
  Sealed(s: Secret<Int>)
end
function keep(k: Key) returns Secret<UInt64>
  let held = k
  return held
end
function make(k: UInt64) returns Cred
  return Cred(key: secret(k), tag: 1)
end
function loops(take k: Secret<UInt64>, n: Int) returns Int
  let a: Secret<UInt64> = secret<UInt64>(7)
  var i = 0
  while i < n
    let b = secret(i)
    i = i + 1
    if i == 2
      continue
    end
    if i == 5
      break
    end
    if i == 7
      return i
    end
  end
  return 0
end
function open(p: Packet) returns Int
  match p
    case Open(v)
      return v
    case Sealed(s)
      let c = makeCred(s)
      return c.tag
  end
end
function peek(p: Packet) returns Int
  let v = match p
    case Open(v)
      v
    case Sealed(s)
      0
  end
  return v
end
function makeCred(s: Secret<Int>) returns Cred
  let _ = s
  return Cred(key: secret<UInt64>(1), tag: 2)
end
";

// @sace-calls lower
// @sace-calls function
// @sace-calls sec
// @sace-calls place_qual
// @sace-calls ret_qual
/// `Secret<T>` lowers to `T` in signatures, `let`s, record fields and through `unit` aliases;
/// the wrappers are recorded as qualifiers.
#[test]
fn secret_types_lower_to_their_representation() -> Result<(), String> {
    let mir = lower(SRC)?;
    let key = mir.records.get("Cred").and_then(|r| r.fields.first()).map(|f| f.ty.clone());
    assert_eq!(key, Some(U64));
    assert_eq!(mir.scrubs.fields.get("Cred"), Some(&vec![vec![sec(), SecretQual::Plain]]));
    let keep = function(&mir, "keep")?;
    assert_eq!(keep.params.first().map(|p| p.ty.clone()), Some(U64));
    assert_eq!(mir.scrubs.place_qual("keep", "k", &[]), &sec(), "a `unit` alias keeps `Secret`");
    assert_eq!((&keep.ret, mir.scrubs.ret_qual("keep")), (&U64, &sec()));
    let held = keep.body.iter().find_map(|s| match s {
        MirStmt::Let { name, ty, .. } if name == "held" => Some(ty.clone()),
        _ => None,
    });
    assert_eq!((held, mir.scrubs.place_qual("keep", "held", &[])), (Some(U64), &sec()));
    let sealed = mir.choices.get("Packet").and_then(|c| c.variants.get(1)).and_then(|v| v.fields.first()).map(|f| f.ty.clone());
    assert_eq!(sealed, Some(MirType::Int(IntWidth::Int64)));
    assert_eq!(mir.scrubs.fields.get("Packet"), Some(&vec![vec![SecretQual::Plain], vec![sec()]]));
    assert!(type_holds_secret(&mir, &MirType::Record("Cred".to_string())));
    Ok(())
}

// @sace-calls lower
// @sace-calls function
// @sace-calls drop_count
/// Locals, `take` params and match bindings get a `Drop` on scope end, `break`, `continue`
/// and every `return` (verified exhaustively by `verify_mir` inside `lower`).
#[test]
fn secret_bindings_are_dropped_on_every_exit() -> Result<(), String> {
    let mir = lower(SRC)?;
    let loops = function(&mir, "loops")?;
    // `b`: `continue`, `break`, `return i`, loop-body end. `a`, `k`: `return i`, `return 0`.
    assert_eq!((drop_count(loops, "b"), drop_count(loops, "a"), drop_count(loops, "k")), (4, 2, 2));
    let open = function(&mir, "open")?;
    assert_eq!((drop_count(open, "s"), drop_count(open, "c")), (1, 1), "match binding and arm local");
    assert_eq!(drop_count(open, "v"), 0, "non-secret bindings are not dropped");
    assert_eq!(drop_count(function(&mir, "peek")?, "s"), 1, "match-expression binding");
    assert_eq!(drop_count(function(&mir, "keep")?, "held"), 1, "the returned value is a parked copy");
    assert_eq!(drop_count(function(&mir, "keep")?, "k"), 0, "a `read` param is scrubbed by its owner");
    assert_eq!(drop_count(function(&mir, "makeCred")?, "_"), 1);
    Ok(())
}

// @sace-calls lower
// @sace-calls drops
// @sace-calls verify_mir
// @sace-calls drop_scrub
// @sace-calls local_type
/// Removing any one secret `Drop` makes `verify_mir` fail; every whole-local scrub `Drop` the
/// backends compile carries a non-empty scrub plan.
#[test]
fn verify_rejects_a_missing_scrub_and_every_scrub_has_a_plan() -> Result<(), String> {
    let mir = lower(SRC)?;
    let mut broken = mir.clone();
    let f = broken.functions.iter_mut().find(|f| f.name == "loops").ok_or("missing `loops`")?;
    let at = f.body.iter().position(|s| matches!(s, MirStmt::Drop(p) if p.local == "a")).ok_or("no final drop of `a`")?;
    f.body.remove(at);
    let err = verify_mir(&broken).map_err(|e| e.to_string()).err().ok_or("missing drop accepted")?;
    assert!(err.contains("secret local `a` is not dropped"), "{err}");
    for f in &mir.functions {
        let mut names = Vec::new();
        drops(&f.body, &mut names);
        for name in names {
            let place = MirPlace { local: name.clone(), fields: Vec::new(), ty: local_type(f, &name).ok_or("untyped drop")? };
            let plan = drop_scrub(&mir, &f.name, &place).ok_or_else(|| format!("`{}`: `{name}` drops without a plan", f.name))?;
            assert!(!plan.ops.is_empty() && plan.zeroes_storage(), "`{}`: `{name}`", f.name);
        }
    }
    Ok(())
}

/// The type of local `name` of `f` (a parameter, or a top-level / nested `let` or binding).
fn local_type(f: &MirFunction, name: &str) -> Option<MirType> {
    let mut found = f.params.iter().find(|p| p.name == name).map(|p| p.ty.clone());
    crate::mir::refs::for_each_stmt(&f.body, &mut |s| match s {
        MirStmt::Let { name: n, ty, .. } if n == name => found = Some(ty.clone()),
        MirStmt::Match { arms, .. } => {
            for a in arms {
                if let crate::mir::MirPattern::Variant { bindings, .. } = &a.pattern {
                    found = bindings.iter().find(|b| b.local == name).map(|b| b.ty.clone()).or(found.take());
                }
            }
        }
        _ => {}
    });
    found
}

// @sace-calls lower
/// Secrets in runtime-managed storage fail closed with the gap message.
#[test]
fn unscrubbable_secrets_are_rejected() {
    let cases = [
        "function f() returns Int effects [alloc]\n  let q = queueNew<Secret<UInt64>>()\n  return queueLength(q)\nend\n",
        "function f(d: Secret<Decimal>) returns Int\n  return 0\nend\n",
    ];
    for src in cases {
        let err = lower(src).err().unwrap_or_default();
        assert!(err.contains("cannot be scrubbed"), "{src}: {err}");
    }
}

// @sace-calls verify_mir
// @sace-calls sec
/// `Drop` stays rejected on plain scalars and is accepted on secret storage.
#[test]
fn drop_is_allowed_only_on_owning_or_secret_places() {
    let f = |ty: MirType, qual: SecretQual| {
        let place = MirPlace { local: "x".to_string(), fields: Vec::new(), ty: ty.clone() };
        let body = vec![
            MirStmt::Let { name: "x".to_string(), ty: ty.clone(), value: MirExpr::new(ty, MirExprKind::Zero) },
            MirStmt::Drop(place),
            MirStmt::Return(None),
        ];
        let func = MirFunction { name: "f".to_string(), params: Vec::new(), ret: MirType::Unit, pure: true, body, dec_frame: MirDecFrame::Skip, keep_decimals: Vec::new(), origin: crate::mir::MirFnOrigin::User, linkage: crate::mir::MirLinkage::Export };
        let mut mir = MirModule { functions: vec![func], ..MirModule::default() };
        let places = [("x".to_string(), [(Vec::new(), qual)].into_iter().collect())].into_iter().collect();
        mir.scrubs.fns.insert("f".to_string(), FnSecrets { ret: SecretQual::Plain, places });
        verify_mir(&mir)
    };
    let plain = f(U64, SecretQual::Plain);
    assert!(matches!(plain, Err(MirError::Verify { message, .. }) if message.contains("without `Own` boxes or secret storage")));
    assert_eq!(f(U64, sec()), Ok(()));
}

/// A call result `Result<record with a Secret<Bytes> field, _>` matched by user code.
const SECRET_RESULT: &str = "record KeyPair
  pk: Bytes
  sk: Secret<Bytes>
end
function keygen() returns Result<KeyPair, Int> effects [alloc]
  let k = KeyPair(pk: bytesNew(), sk: secret(bytesNew()))
  return Ok(k)
end
function useKey(k: Secret<Bytes>) returns Int
  return 1
end
function signWith() returns Int effects [alloc]
  match keygen()
    case Ok(kp)
      return useKey(kp.sk) + 41
    case Err(_)
      return 0
  end
end
";

/// `body` without its whole-local `Drop`s of locals named `prefix..` (nested bodies included).
fn strip_drops(body: &mut Vec<MirStmt>, prefix: &str) {
    body.retain(|s| !matches!(s, MirStmt::Drop(p) if p.fields.is_empty() && p.local.starts_with(prefix)));
    for stmt in body {
        match stmt {
            MirStmt::If { then_body, else_body, .. } => {
                strip_drops(then_body, prefix);
                strip_drops(else_body, prefix);
            }
            MirStmt::While { body, .. } | MirStmt::ForRange { body, .. } => strip_drops(body, prefix),
            MirStmt::Match { arms, .. } => arms.iter_mut().for_each(|a| strip_drops(&mut a.body, prefix)),
            _ => {}
        }
    }
}

// @sace-calls lower
// @sace-calls function
// @sace-calls drops
// @sace-calls drop_count
// @sace-calls strip_drops
// @sace-calls apply_direct_ownership
// @sace-calls insert_scope_releases
// @sace-calls verify_mir_native
/// SAL 1.1.5 W4A: the scrubbed scrutinee of such a `match` is released through a `$sec` copy
/// saved before its scrub `Drop` (whose handle words it zeroes), and the copy is scrubbed after
/// the release on both arms. Neon Sign-Off P0-2: each release `match` payload binding (`$rb.N`,
/// a stack copy of the `KeyPair` payload) is scrubbed after its releases too, and
/// `verify_mir_native` exempts no compiler binding: without those `Drop`s it rejects the body.
#[test]
fn released_secret_choice_payloads_verify_natively() -> Result<(), String> {
    let mut mir = lower(SECRET_RESULT)?;
    crate::mir::own_pass::apply_direct_ownership(&mut mir).map_err(|e| e.to_string())?;
    assert!(crate::mir::own_pass::insert_scope_releases(&mut mir) >= 4, "pk + sk released on both arms");
    crate::mir::verify_mir_native(&mir).map_err(|e| e.to_string())?;
    let f = function(&mir, "signWith")?;
    let mut dropped = Vec::new();
    drops(&f.body, &mut dropped);
    let copies: Vec<&String> = dropped.iter().filter(|n| n.starts_with("$sec.")).collect();
    assert_eq!(copies.len(), 2, "one scrubbed copy per arm: {dropped:?}");
    assert_eq!(drop_count(f, "$sec"), 2, "the scrutinee is still scrubbed on both arms: {dropped:?}");
    assert_eq!(dropped.iter().filter(|n| n.starts_with("$rb.")).count(), 2, "one scrubbed payload binding per arm: {dropped:?}");
    let mut bypass = mir.clone();
    for g in &mut bypass.functions {
        strip_drops(&mut g.body, "$rb.");
    }
    let err = crate::mir::verify_mir_native(&bypass).map_or_else(|e| e.to_string(), |()| "accepted".to_string());
    assert!(err.contains("secret local `$rb."), "an unscrubbed payload binding is rejected: {err}");
    Ok(())
}
