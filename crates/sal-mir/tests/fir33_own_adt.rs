//! `FIR` 3.3: copy-on-write `Own<T>` boxes erase to their payloads, so recursive `choice` ADTs
//! (a persistent binary tree, a compiler AST, a mutually recursive rose tree) and the
//! structural / mutual recursion over them lower to `FirFn`s with their contracts and every
//! obligation site intact; recursive types name themselves (no infinite unfolding), the
//! canonical print and `fir_fn_hash` stay finite, deterministic and edit-sensitive, and what
//! has no exact value (a secret box, an infinite all-zero value) still fails closed.

mod common;

use common::check_sal;
use sal_core::numeric::IntWidth;
use sal_mir::facts::fir_fn_hash;
use sal_mir::fir::{
    FirChoice, FirError, FirModule, FirType, FirVariant, SiteKind, fir_owner_recursion, fir_recursive_types, lower_fir_fn,
    lower_module_to_fir, lower_spec_to_fir_partial, print_fir_fn,
};
use sal_mir::spec::lower_module_to_spec_mir;

const PTREE: &str = r"choice PTree
  Leaf
  Node(left: Own<PTree>, right: Own<PTree>, key: Int, val: Int)
end
record Forest
  first: Own<PTree>
  count: Int
end
function size(t: PTree) returns Int
  ensures result >= 0
  return match t
    case Leaf
      0
    case Node(left, right, key, val)
      1 + size(unbox(left)) + size(unbox(right))
  end
end
function max2(a: Int, b: Int) returns Int
  if a > b
    return a
  end
  return b
end
function height(t: PTree) returns Int
  return match t
    case Leaf
      0
    case Node(left, right, key, val)
      1 + max2(height(unbox(left)), height(unbox(right)))
  end
end
function containsAt(k: Int, key: Int, l: PTree, r: PTree) returns Bool
  if k == key
    return true
  end
  if k < key
    return contains(l, k)
  end
  return contains(r, k)
end
function contains(t: PTree, k: Int) returns Bool
  return match t
    case Leaf
      false
    case Node(left, right, key, val)
      containsAt(k, key, unbox(left), unbox(right))
  end
end
function insertAt(take l: PTree, take r: PTree, key: Int, val: Int, k: Int, v: Int) returns PTree effects [alloc]
  requires k >= 0
  if k == key
    return Node(left: own(l), right: own(r), key: key, val: v)
  end
  if k < key
    return Node(left: own(insert(take l, k, v)), right: own(r), key: key, val: val)
  end
  return Node(left: own(l), right: own(insert(take r, k, v)), key: key, val: val)
end
function insert(take t: PTree, k: Int, v: Int) returns PTree effects [alloc]
  requires k >= 0
  return match t
    case Leaf
      Node(left: own(Leaf), right: own(Leaf), key: k, val: v)
    case Node(left, right, key, val)
      insertAt(take unbox(take left), take unbox(take right), key, val, k, v)
  end
end
function forestSize(f: Forest) returns Int
  return size(unbox(f.first)) + f.count
end
function copyTree(t: PTree) returns PTree effects [alloc]
  let c = t
  return c
end
function inc(x: Int) returns Int
  requires x < 100
  return x + 1
end
";

const EXPR: &str = r"choice Expr
  Lit(v: Int)
  Neg(e: Own<Expr>)
  Add(a: Own<Expr>, b: Own<Expr>)
end
function eval(e: Expr) returns Int
  return match e
    case Lit(v)
      v
    case Neg(x)
      0 - eval(unbox(x))
    case Add(a, b)
      eval(unbox(a)) + eval(unbox(b))
  end
end
function isLit(e: Expr) returns Bool
  return match e
    case Lit(v)
      true
    case Neg(x)
      false
    case Add(a, b)
      false
  end
end
function litVal(e: Expr) returns Int
  return match e
    case Lit(v)
      v
    case Neg(x)
      0
    case Add(a, b)
      0
  end
end
function foldNeg(take x: Expr) returns Expr effects [alloc]
  if isLit(x)
    return Lit(v: 0 - litVal(x))
  end
  return Neg(e: own(x))
end
function foldAdd(take a: Expr, take b: Expr) returns Expr effects [alloc]
  if isLit(a) and isLit(b)
    return Lit(v: litVal(a) + litVal(b))
  end
  return Add(a: own(a), b: own(b))
end
function constFold(e: Expr) returns Expr effects [alloc]
  return match e
    case Lit(v)
      Lit(v: v)
    case Neg(x)
      foldNeg(take constFold(unbox(x)))
    case Add(a, b)
      foldAdd(take constFold(unbox(a)), take constFold(unbox(b)))
  end
end
";

const ROSE: &str = r"choice Rose
  Bud(v: Int)
  Branch(v: Int, kids: Own<Kids>)
end
choice Kids
  Nil
  Cons(head: Own<Rose>, tail: Own<Kids>)
end
function roseSum(r: Rose) returns Int
  return match r
    case Bud(v)
      v
    case Branch(v, kids)
      v + kidsSum(unbox(kids))
  end
end
function kidsSum(k: Kids) returns Int
  return match k
    case Nil
      0
    case Cons(head, tail)
      roseSum(unbox(head)) + kidsSum(unbox(tail))
  end
end
";

fn fir(src: &str) -> FirModule {
    lower_module_to_fir(&check_sal(src), None).unwrap_or_else(|e| panic!("FIR: {e}"))
}

fn printed(m: &FirModule, name: &str) -> String {
    print_fir_fn(m, m.function(name).unwrap_or_else(|| panic!("no FIR fn `{name}`")))
}

fn self_ty(name: &str) -> FirType {
    FirType::Choice(name.to_string())
}

#[test]
fn persistent_tree_lowers_with_a_self_referencing_choice() {
    let m = fir(PTREE);
    let int = FirType::Int(IntWidth::Int64);
    let node = FirVariant {
        name: "Node".to_string(),
        tag: 1,
        fields: vec![("left".to_string(), self_ty("PTree")), ("right".to_string(), self_ty("PTree")), ("key".to_string(), int.clone()), ("val".to_string(), int.clone())],
    };
    let leaf = FirVariant { name: "Leaf".to_string(), tag: 0, fields: Vec::new() };
    assert_eq!(m.choices.get("PTree"), Some(&FirChoice { name: "PTree".to_string(), variants: vec![leaf, node] }));
    let forest = m.records.get("Forest").expect("record holding `Own<PTree>`");
    assert_eq!(forest.fields, vec![("first".to_string(), self_ty("PTree")), ("count".to_string(), int)]);
    for name in ["size", "height", "contains", "containsAt", "insert", "insertAt", "forestSize", "copyTree"] {
        let text = printed(&m, name);
        assert!(text.contains("(choice PTree (Leaf#0) (Node#1 (left choice:PTree) (right choice:PTree)"), "{name}:\n{text}");
        assert!(!text.contains("Own"), "`Own` is erased: {name}:\n{text}");
    }
    assert_eq!(fir_recursive_types(&m).into_iter().collect::<Vec<_>>(), vec!["PTree".to_string()], "`Forest` only reaches `PTree`");
}

#[test]
fn structural_recursion_keeps_contracts_and_sites() {
    let m = fir(PTREE);
    let size = m.function("size").expect("size");
    assert_eq!(size.ensures.len(), 1, "the `ensures` clause survives");
    assert!(size.sites.iter().any(|s| s.kind == SiteKind::Ensures) && size.sites.iter().any(|s| s.kind == SiteKind::AddOverflow), "{:?}", size.sites);
    assert_eq!(printed(&m, "size").matches("(call size").count(), 2, "both subtrees recurse:\n{}", printed(&m, "size"));
    let insert = m.function("insert").expect("insert");
    assert_eq!(insert.requires.len(), 1);
    let at = printed(&m, "insertAt");
    assert!(at.contains("(requires insert#0") && at.contains("(call insert"), "mutual recursion checks the callee's `requires`:\n{at}");
    assert!(m.function("insertAt").expect("insertAt").sites.iter().any(|s| s.kind == SiteKind::Requires));
    assert!(printed(&m, "insert").contains("(call insertAt"), "`unbox(take ..)` moves lower to plain values");
    assert!(printed(&m, "containsAt").contains("(call contains") && printed(&m, "contains").contains("(call containsAt"));
    for name in ["size", "height", "insert", "insertAt", "contains", "containsAt", "forestSize"] {
        assert!(fir_owner_recursion(&m, name).is_some(), "{name} needs an inductive model");
    }
    assert_eq!(fir_owner_recursion(&m, "inc"), None, "a scalar function needs none");
    assert_eq!(fir_owner_recursion(&m, "max2"), None);
}

#[test]
fn compiler_ast_eval_and_const_fold_lower() {
    let m = fir(EXPR);
    let c = m.choices.get("Expr").expect("Expr");
    let shapes: Vec<(&str, Vec<&FirType>)> = c.variants.iter().map(|v| (v.name.as_str(), v.fields.iter().map(|(_, t)| t).collect())).collect();
    let e = self_ty("Expr");
    assert_eq!(shapes, vec![("Lit", vec![&FirType::Int(IntWidth::Int64)]), ("Neg", vec![&e]), ("Add", vec![&e, &e])]);
    assert!(printed(&m, "eval").contains("(call eval") && m.function("eval").expect("eval").sites.iter().any(|s| s.kind == SiteKind::SubOverflow));
    let fold = printed(&m, "constFold");
    assert!(fold.contains("(call constFold") && fold.contains("(call foldNeg") && fold.contains("(call foldAdd"), "{fold}");
    assert!(printed(&m, "foldAdd").contains("(ctor choice:Expr.Add#2"), "{}", printed(&m, "foldAdd"));
    assert_eq!(fir_owner_recursion(&m, "isLit").map(|s| s.contains("recursive type `Expr`")), Some(true));
}

#[test]
fn mutually_recursive_choices_lower_and_name_each_other() {
    let m = fir(ROSE);
    assert_eq!(fir_recursive_types(&m).into_iter().collect::<Vec<_>>(), vec!["Kids".to_string(), "Rose".to_string()]);
    let kids = printed(&m, "kidsSum");
    assert!(kids.contains("(head choice:Rose)") && kids.contains("(tail choice:Kids)") && kids.contains("(call roseSum"), "{kids}");
}

#[test]
fn fir_hash_is_finite_deterministic_and_edit_sensitive() {
    let (a, b) = (fir(PTREE), fir(PTREE));
    for name in ["size", "insert", "insertAt", "contains", "forestSize"] {
        let (fa, fb) = (a.function(name).expect("fn"), b.function(name).expect("fn"));
        assert_eq!(print_fir_fn(&a, fa), print_fir_fn(&b, fb), "{name}: canonical print is deterministic");
        assert_eq!(fir_fn_hash(&a, fa), fir_fn_hash(&b, fb), "{name}: hash is deterministic");
    }
    let hash = |m: &FirModule, name: &str| fir_fn_hash(m, m.function(name).expect("fn"));
    let body_edit = fir(&PTREE.replace("1 + size(unbox(left))", "2 + size(unbox(left))"));
    assert_ne!(hash(&a, "size"), hash(&body_edit, "size"), "a body edit changes the hash");
    assert_ne!(hash(&a, "forestSize"), hash(&body_edit, "forestSize"), "so does a transitive callee edit");
    assert_eq!(hash(&a, "inc"), hash(&body_edit, "inc"), "an unrelated function keeps its hash");
    let type_edit = fir(&PTREE.replace("key: Int, val: Int)", "key: Int, val: Int, mark: Bool)").replace("case Node(left, right, key, val)", "case Node(left, right, key, val, mark)").replace("key: k, val: v)", "key: k, val: v, mark: true)").replace("key: key, val: v)", "key: key, val: v, mark: true)").replace("key: key, val: val)", "key: key, val: val, mark: true)"));
    assert_ne!(hash(&a, "height"), hash(&type_edit, "height"), "a field added to the recursive type changes the hash");
    assert_ne!(hash(&a, "insert"), hash(&type_edit, "insert"));
}

/// Wave 5A-1: the type-level `Own` guards match `own(x)`: a box whose payload holds a runtime
/// handle (`Own<Array<String, 2>>`, `Own<BoxedStr>`, a `StrTree` node carrying a `String`) or
/// `Secret<T>` storage (an `Array<Own<Secret<Int>>, 2>` field, an `Own<Secret<Int>>` parameter)
/// fails closed even where no `own(..)` builds one.
const OWN_TYPE_GAPS: &str = "record BoxedStr\n  s: String\nend\nchoice StrTree\n  Leaf\n  Node(l: Own<StrTree>, s: String)\nend\nrecord SecArr\n  xs: Array<Own<Secret<Int>>, 2>\n  n: Int\nend\n\
function ownArr(o: Own<Array<String, 2>>) returns Int\n  return 0\nend\nfunction ownBoxed(o: Own<BoxedStr>) returns Int\n  return 0\nend\n\
function isLeaf(t: StrTree) returns Bool\n  return match t\n    case Leaf\n      true\n    case Node(l, s)\n      false\n  end\nend\n\
function secArr(r: SecArr) returns Int\n  return r.n\nend\nfunction ownSecretParam(o: Own<Secret<Int>>) returns Int\n  return 0\nend\n\
function plain(x: Int) returns Int\n  return x\nend\n";

#[test]
fn own_types_holding_handles_or_secrets_fail_closed() {
    let spec = lower_module_to_spec_mir(&check_sal(OWN_TYPE_GAPS), None).expect("spec");
    let (partial, skipped) = lower_spec_to_fir_partial(&spec);
    let reason = |name: &str| skipped.iter().find(|(n, _)| n == name).map(|(_, e)| e.to_string()).unwrap_or_else(|| panic!("{name} must fail closed: {skipped:?}"));
    for name in ["ownArr", "ownBoxed", "isLeaf"] {
        assert!(reason(name).contains("an `Own` box holding a runtime handle"), "{name}: {}", reason(name));
    }
    for name in ["secArr", "ownSecretParam"] {
        assert!(reason(name).contains("`Secret<T>` values in an `Own` box"), "{name}: {}", reason(name));
    }
    assert!(partial.function("plain").is_some(), "an unrelated function still lowers: {skipped:?}");
}

#[test]
fn infinite_zero_values_and_secret_boxes_fail_closed() {
    let src = "choice Loop\n  More(next: Own<Loop>)\n  Done\nend\nfunction depth(l: Loop) returns Int\n  return match l\n    case More(next)\n      1 + depth(unbox(next))\n    case Done\n      0\n  end\nend\nfunction one(x: Int) returns Int\n  return x\nend\n";
    let module = check_sal(src);
    let err = lower_module_to_fir(&module, None).expect_err("`Loop`'s all-zero value `More(More(..))` is infinite");
    assert!(matches!(&err, FirError::Unsupported { feature, .. } if feature.contains("finite all-zero value")), "{err}");
    let spec = lower_module_to_spec_mir(&module, None).expect("spec");
    let (partial, skipped) = lower_spec_to_fir_partial(&spec);
    assert!(partial.function("one").is_some() && partial.function("depth").is_none(), "only `depth` is skipped: {skipped:?}");
    let secret = "function boxedSecret(x: Int) returns Int effects [alloc]\n  let o = own(secret(x))\n  let k = unbox(take o)\n  let _ = k\n  return 9\nend\n";
    let spec = lower_module_to_spec_mir(&check_sal(secret), None).expect("spec");
    let err = lower_fir_fn(&spec, "boxedSecret").expect_err("a secret box fails closed");
    assert!(matches!(&err, FirError::Unsupported { feature, .. } if feature.contains("Secret")), "{err}");
}
