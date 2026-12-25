use sal_core::{
    ContractClause, Expr, Item, Stmt, SymbolRef, SymbolRefKind, Visibility, extract_contract,
    extract_refs, parse_item, parse_module, pretty_print_item, pretty_print_module,
};

fn assert_roundtrip(src: &str) {
    let m1 = parse_module(src).unwrap_or_else(|e| panic!("parse failed: {e}\n{src}"));
    let printed = pretty_print_module(&m1);
    let m2 = parse_module(&printed)
        .unwrap_or_else(|e| panic!("re-parse failed: {e}\n--- printed ---\n{printed}"));
    assert!(
        m1.eq_ignoring_spans(&m2),
        "AST mismatch after pretty-print roundtrip:\n--- printed ---\n{printed}"
    );
}

#[test]
fn unsafe_do_statement_and_expression_roundtrip() {
    let src = "\
unsafe function map_mem(len: Int) returns Int effects [ffi]
do
  unsafe do
    let a = raw_alloc(len)
    raw_touch(a)
  end
  let ptr = unsafe do
    let p = raw_alloc(len)
    p
  end
  return ptr
end
";
    let m = parse_module(src).expect("parse unsafe do");
    let Item::Fn(f) = &m.items[0] else { panic!("expected fn") };
    assert!(f.sig.is_unsafe);
    assert!(!f.sig.is_ghost);
    assert!(matches!(f.body[0], Stmt::Unsafe { .. }));
    assert!(matches!(f.body[1], Stmt::Let { value: Expr::Unsafe { .. }, .. }));
    assert_roundtrip(src);
}

#[test]
fn unsafe_and_ghost_item_modifiers_and_visibility() {
    let src = "\
public unsafe function pub_uf() returns Int
do
  return 1
end

private unsafe function priv_uf() returns Int
do
  return 2
end

public unsafe extern function raw_mmap(len: Int) returns Int effects [ffi]
private extern unsafe function raw_munmap(addr: Int, len: Int) returns Int effects [ffi]

public ghost function spec_len(n: Int) returns Int
do
  return n
end

private ghost choice FreeChain
  Empty
  Node(next: Int)
end
";
    let m = parse_module(src).expect("parse modifiers");
    assert_eq!(m.items.len(), 6);
    assert!(matches!(&m.items[0], Item::Fn(f) if f.sig.is_unsafe && f.sig.visibility == Visibility::Public));
    assert!(matches!(&m.items[1], Item::Fn(f) if f.sig.is_unsafe && f.sig.visibility == Visibility::Private));
    assert!(matches!(&m.items[2], Item::ExternFn(s) if s.is_unsafe && s.visibility == Visibility::Public));
    assert!(matches!(&m.items[3], Item::ExternFn(s) if s.is_unsafe && s.visibility == Visibility::Private));
    assert!(matches!(&m.items[4], Item::Fn(f) if f.sig.is_ghost && !f.sig.is_unsafe));
    assert!(matches!(&m.items[5], Item::Choice(c) if c.is_ghost && c.visibility == Visibility::Private));

    // Contract surfaces distinguish unsafe/ghost modifiers.
    let safe_fn = parse_item("function f() returns Int do\n  return 1\nend").expect("safe");
    let unsafe_fn = parse_item("unsafe function f() returns Int do\n  return 1\nend").expect("unsafe");
    let ghost_fn = parse_item("ghost function f() returns Int do\n  return 1\nend").expect("ghost");
    assert_ne!(extract_contract(&safe_fn).hash, extract_contract(&unsafe_fn).hash);
    assert_ne!(extract_contract(&safe_fn).hash, extract_contract(&ghost_fn).hash);
    assert_ne!(extract_contract(&unsafe_fn).hash, extract_contract(&ghost_fn).hash);

    let plain_ch = parse_item("choice C\n  A\nend").expect("choice");
    let ghost_ch = parse_item("ghost choice C\n  A\nend").expect("ghost choice");
    assert_ne!(extract_contract(&plain_ch).hash, extract_contract(&ghost_ch).hash);
    assert_roundtrip(src);
}

#[test]
fn record_field_modifiers_invariants_and_fn_decreases() {
    let src = "\
record RawBuffer
  private ptr: Int
  len: Int
  private ghost cap: Int
  ghost private owner: OwnerTag
  invariant self.len >= 0
  invariant self.len <= self.cap
  invariant valid_ptr(self.ptr)
end

function countdown(n: Int) returns Int
  requires n >= 0
  decreases n
  ensures result == 0
do
  if n == 0
    return 0
  end
  return countdown(n - 1)
end
";
    let m = parse_module(src).expect("parse record + decreases");
    let Item::Record(r) = &m.items[0] else { panic!("expected record") };
    assert_eq!(r.fields.len(), 4);
    assert!(r.fields[0].is_private && !r.fields[0].is_ghost);
    assert!(!r.fields[1].is_private && !r.fields[1].is_ghost);
    assert!(r.fields[2].is_private && r.fields[2].is_ghost);
    assert!(r.fields[3].is_private && r.fields[3].is_ghost);
    assert_eq!(r.invariants.len(), 3);

    let r_refs = extract_refs(&m.items[0]);
    assert!(r_refs.contains(&SymbolRef { name: "OwnerTag".into(), kind: SymbolRefKind::TypeRef }));
    assert!(r_refs.contains(&SymbolRef { name: "valid_ptr".into(), kind: SymbolRefKind::Calls }));

    let Item::Fn(f) = &m.items[1] else { panic!("expected fn") };
    assert!(matches!(f.contracts.as_slice(), [
        ContractClause::Requires(..),
        ContractClause::Decreases(..),
        ContractClause::Ensures(..)
    ]));
    assert!(pretty_print_item(&m.items[1]).contains("  decreases n\n"));
    assert_roundtrip(src);
}

#[test]
fn contextual_keywords_remain_valid_identifiers() {
    let src = "\
record Legacy
  private: Bool
  ghost: Int
  invariant: Int
  private ghost: Int
  private invariant: Bool
end

function unsafe(ghost: Int, invariant: Int, decreases: Int) returns Int
do
  let unsafe = ghost + invariant + decreases
  return unsafe
end

function caller(x: Int) returns Int
do
  let r = unsafe(x, 1, 2)
  return r
end
";
    let m = parse_module(src).expect("contextual keywords as identifiers");
    let Item::Record(r) = &m.items[0] else { panic!("expected record") };
    let names: Vec<&str> = r.fields.iter().map(|f| f.name.as_str()).collect();
    assert_eq!(names, vec!["private", "ghost", "invariant", "ghost", "invariant"]);
    assert!(!r.fields[0].is_private && !r.fields[1].is_ghost && !r.fields[2].is_private);
    assert!(r.fields[3].is_private && !r.fields[3].is_ghost);
    assert!(r.fields[4].is_private && !r.fields[4].is_ghost);
    assert!(r.invariants.is_empty());
    assert_roundtrip(src);
}

#[test]
fn combined_phase1_fixture_roundtrips_cleanly() {
    let src = "\
record RawBuffer
  private base: Int
  private len: Int
  invariant self.base >= 0
  invariant self.len >= 0
end

ghost choice FreeChain
  Empty
  Link(head: Int, rest: Int)
end

record Slab
  private buf: RawBuffer
  private ghost free_count: Int
  ghost private chain: FreeChain
  invariant self.free_count >= 0
end

unsafe extern function sys_mmap(len: Int) returns Int effects [ffi]

extern unsafe function sys_munmap(addr: Int, len: Int) returns Int effects [ffi]

ghost function chain_len(n: Int) returns Int
  requires n >= 0
  decreases n
do
  if n == 0
    return 0
  end
  return 1 + chain_len(n - 1)
end

unsafe function mmap(len: Int) returns RawBuffer effects [ffi]
  requires len > 0
  decreases len
do
  let addr = unsafe do
    sys_mmap(len)
  end
  unsafe do
    let _ = sys_munmap(addr, len)
  end
  return RawBuffer(base: addr, len: len)
end
";
    assert_roundtrip(src);
}

#[test]
fn compact_record_syntax_modifiers_contextual_ident_and_contract() {
    let src = "\
compact record Packed
  x: Int
  y: Int
end

public compact record PubPacked
  a: Int
end

private compact record PrivPacked
  b: Int
end

must compact record MustCompact
  handle: Int
end

compact must record CompactMust
  handle: Int
end

function use_compact(compact: Int) returns Int
do
  let compact = compact + 42
  return compact
end
";
    let m = parse_module(src).expect("parse compact records");
    assert_eq!(m.items.len(), 6);
    assert!(matches!(&m.items[0], Item::Record(r) if r.is_compact && !r.is_must && r.visibility == Visibility::Public));
    assert!(matches!(&m.items[1], Item::Record(r) if r.is_compact && !r.is_must && r.visibility == Visibility::Public));
    assert!(matches!(&m.items[2], Item::Record(r) if r.is_compact && !r.is_must && r.visibility == Visibility::Private));
    assert!(matches!(&m.items[3], Item::Record(r) if r.is_compact && r.is_must));
    assert!(matches!(&m.items[4], Item::Record(r) if r.is_compact && r.is_must));

    assert!(pretty_print_item(&m.items[0]).starts_with("compact record Packed\n"));
    assert!(pretty_print_item(&m.items[3]).starts_with("must compact record MustCompact\n"));
    assert!(pretty_print_item(&m.items[4]).starts_with("must compact record CompactMust\n"));

    let plain = parse_item("record P\n  x: Int\nend").expect("plain");
    let compact = parse_item("compact record P\n  x: Int\nend").expect("compact");
    let must_plain = parse_item("must record P\n  x: Int\nend").expect("must plain");
    let must_compact = parse_item("must compact record P\n  x: Int\nend").expect("must compact");
    let compact_must = parse_item("compact must record P\n  x: Int\nend").expect("compact must");

    assert_eq!(extract_contract(&plain).surface, "record P(x:Int)");
    assert_eq!(extract_contract(&compact).surface, "compact record P(x:Int)");
    assert_eq!(extract_contract(&must_plain).surface, "must record P(x:Int)");
    assert_eq!(extract_contract(&must_compact).surface, "must compact record P(x:Int)");
    assert_eq!(extract_contract(&must_compact).hash, extract_contract(&compact_must).hash);
    assert_ne!(extract_contract(&plain).hash, extract_contract(&compact).hash);
    assert_ne!(extract_contract(&must_plain).hash, extract_contract(&must_compact).hash);
    assert_roundtrip(src);
}
