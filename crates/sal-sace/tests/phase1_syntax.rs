use sace_engine::{CompatClass, LanguageAdapter};
use sal_core::{SymbolRef, SymbolRefKind, parse_item};
use sal_sace::{SalAdapter, symbol_refs};

const FIXTURE: &str = "\
record RawBuffer
  private base: Int
  private len: Int
  invariant self.base >= 0
  invariant valid_len(self.len)
end

ghost choice FreeChain
  Empty
  Link(head: Int, buf: RawBuffer)
end

record Slab
  private buf: RawBuffer
  private ghost free_count: Int
  ghost private chain: FreeChain
  invariant self.free_count >= 0
  invariant valid_len(self.free_count)
end

unsafe extern function sys_mmap(len: Int) returns Int effects [ffi]

extern unsafe function sys_munmap(addr: Int, len: Int) returns Int effects [ffi]

ghost function chain_len(n: Int) returns Int
  requires n >= 0
  decreases measure(n)
do
  if n == 0
    return 0
  end
  return 1 + chain_len(n - 1)
end

unsafe function mmap(len: Int) returns RawBuffer effects [ffi]
  requires len > 0
  decreases measure(len)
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

#[test]
fn adapter_parses_contracts_and_refs_for_phase1_syntax() {
    let adapter = SalAdapter::new();
    let module = sal_core::parse_module(FIXTURE).expect("parse combined fixture");
    assert_eq!(module.items.len(), 7);

    // Every item parses via SalAdapter::parse_symbol with a contract.
    for item in &module.items {
        let src = sal_core::pretty_print_item(item);
        let parsed = adapter
            .parse_symbol(&src)
            .unwrap_or_else(|e| panic!("adapter parse failed for {}: {e}\n{src}", item.name()));
        assert!(parsed.contract.is_some(), "missing contract for {}", item.name());
    }

    // Refs inside record invariants, ghost/private fields, decreases, and unsafe do blocks.
    let raw_refs = symbol_refs(&module.items[0]);
    assert!(raw_refs.contains(&SymbolRef { name: "valid_len".into(), kind: SymbolRefKind::Calls }));

    let slab_refs = symbol_refs(&module.items[2]);
    assert!(slab_refs.contains(&SymbolRef { name: "RawBuffer".into(), kind: SymbolRefKind::TypeRef }));
    assert!(slab_refs.contains(&SymbolRef { name: "FreeChain".into(), kind: SymbolRefKind::TypeRef }));
    assert!(slab_refs.contains(&SymbolRef { name: "valid_len".into(), kind: SymbolRefKind::Calls }));

    let chain_refs = symbol_refs(&module.items[5]);
    assert!(chain_refs.contains(&SymbolRef { name: "measure".into(), kind: SymbolRefKind::Calls }));

    let mmap_refs = symbol_refs(&module.items[6]);
    assert!(mmap_refs.contains(&SymbolRef { name: "RawBuffer".into(), kind: SymbolRefKind::TypeRef }));
    assert!(mmap_refs.contains(&SymbolRef { name: "measure".into(), kind: SymbolRefKind::Calls }));
    assert!(mmap_refs.contains(&SymbolRef { name: "sys_mmap".into(), kind: SymbolRefKind::Calls }));
    assert!(mmap_refs.contains(&SymbolRef { name: "sys_munmap".into(), kind: SymbolRefKind::Calls }));
}

#[test]
fn contract_compat_detects_modifier_invariant_and_decreases_changes() {
    let adapter = SalAdapter::new();
    let contract = |src: &str| {
        adapter
            .parse_symbol(src)
            .unwrap_or_else(|e| panic!("parse {src}: {e}"))
            .contract
            .expect("contract")
    };

    // Body-only change inside `unsafe do ... end` is Identical.
    let f1 = contract("unsafe function mmap(n: Int) returns Int do\n  let p = unsafe do\n    raw_a(n)\n  end\n  return p\nend\n");
    let f2 = contract("unsafe function mmap(n: Int) returns Int do\n  let p = unsafe do\n    raw_b(n)\n  end\n  return p\nend\n");
    assert_eq!(adapter.classify_compat(&f1, &f2), CompatClass::Identical);

    // Toggling `unsafe` or changing `decreases` is Breaking.
    let f_safe = contract("function mmap(n: Int) returns Int do\n  return n\nend\n");
    assert_eq!(adapter.classify_compat(&f1, &f_safe), CompatClass::Breaking);

    let d1 = contract("function cd(n: Int) returns Int\n  decreases n\ndo\n  return n\nend\n");
    let d2 = contract("function cd(n: Int) returns Int\n  decreases n + 1\ndo\n  return n\nend\n");
    assert_eq!(adapter.classify_compat(&d1, &d2), CompatClass::Breaking);

    // Toggling field `private`/`ghost` or changing record `invariant` is Breaking.
    let r1 = contract("record Buf\n  private len: Int\n  invariant self.len >= 0\nend\n");
    let r2 = contract("record Buf\n  len: Int\n  invariant self.len >= 0\nend\n");
    let r3 = contract("record Buf\n  private len: Int\n  invariant self.len > 0\nend\n");
    assert_eq!(adapter.classify_compat(&r1, &r2), CompatClass::Breaking);
    assert_eq!(adapter.classify_compat(&r1, &r3), CompatClass::Breaking);

    // Toggling `ghost choice` is Breaking.
    let c1 = contract("choice FreeChain\n  Empty\nend\n");
    let c2 = contract("ghost choice FreeChain\n  Empty\nend\n");
    assert_eq!(adapter.classify_compat(&c1, &c2), CompatClass::Breaking);
}

#[test]
fn rename_handles_phase1_modifiers_invariants_decreases_and_unsafe_do() {
    let adapter = SalAdapter::new();

    // Rename `RawBuffer` -> `PageBuffer` across record decl, ghost choice field, Slab field,
    // unsafe function return type, and constructor call.
    let (renamed, count) = adapter.rename_symbol_body("sal", FIXTURE, "RawBuffer", "PageBuffer", true).expect("rename RawBuffer");
    assert_eq!(count, 5, "renamed:\n{renamed}");
    assert!(renamed.contains("record PageBuffer\n"));
    assert!(renamed.contains("Link(head: Int, buf: PageBuffer)"));
    assert!(renamed.contains("private buf: PageBuffer"));
    assert!(renamed.contains("unsafe function mmap(len: Int) returns PageBuffer"));
    assert!(renamed.contains("return PageBuffer(base: addr, len: len)"));

    // Rename `FreeChain` -> `FreeList` across `ghost choice` decl and `ghost private` field.
    let (renamed_fc, count_fc) = adapter.rename_symbol_body("sal", FIXTURE, "FreeChain", "FreeList", true).expect("rename FreeChain");
    assert_eq!(count_fc, 2, "renamed:\n{renamed_fc}");
    assert!(renamed_fc.contains("ghost choice FreeList\n"));
    assert!(renamed_fc.contains("ghost private chain: FreeList"));

    // Rename `valid_len` -> `is_valid_len` inside record `invariant` clauses.
    let (renamed_inv, count_inv) = adapter.rename_symbol_body("sal", FIXTURE, "valid_len", "is_valid_len", false).expect("rename valid_len");
    assert_eq!(count_inv, 2, "renamed:\n{renamed_inv}");
    assert!(renamed_inv.contains("invariant is_valid_len(self.len)"));
    assert!(renamed_inv.contains("invariant is_valid_len(self.free_count)"));

    // Rename `sys_mmap` -> `os_mmap` across `unsafe extern function` decl and `unsafe do` expr.
    let (renamed_mm, count_mm) = adapter.rename_symbol_body("sal", FIXTURE, "sys_mmap", "os_mmap", true).expect("rename sys_mmap");
    assert_eq!(count_mm, 2, "renamed:\n{renamed_mm}");
    assert!(renamed_mm.contains("unsafe extern function os_mmap("));
    assert!(renamed_mm.contains("os_mmap(len)"));

    // Rename `sys_munmap` -> `os_munmap` across `extern unsafe function` decl and `unsafe do` stmt.
    let (renamed_un, count_un) = adapter.rename_symbol_body("sal", FIXTURE, "sys_munmap", "os_munmap", true).expect("rename sys_munmap");
    assert_eq!(count_un, 2, "renamed:\n{renamed_un}");
    assert!(renamed_un.contains("extern unsafe function os_munmap("));
    assert!(renamed_un.contains("os_munmap(addr, len)"));

    // Rename `measure` -> `rank` inside function `decreases` clauses.
    let (renamed_dec, count_dec) = adapter.rename_symbol_body("sal", FIXTURE, "measure", "rank", false).expect("rename measure");
    assert_eq!(count_dec, 2, "renamed:\n{renamed_dec}");
    assert!(renamed_dec.contains("decreases rank(n)"));
    assert!(renamed_dec.contains("decreases rank(len)"));

    // Local Fn shadowing inside `unsafe do ... end` does not leak past its `end`.
    let scoped = "\
unsafe function run(x: Int) returns Int
do
  unsafe do
    let helper = function(v: Int) returns Int do
      return v
    end
    let _ = helper(x)
  end
  return helper(x)
end
";
    let (renamed_sc, count_sc) = adapter.rename_symbol_body("sal", scoped, "helper", "global_helper", false).expect("scoped rename");
    assert_eq!(count_sc, 1, "renamed:\n{renamed_sc}");
    assert!(renamed_sc.contains("let _ = helper(x)"));
    assert!(renamed_sc.contains("return global_helper(x)"));

    // Ensure the parsed item has `helper` as a call ref (from the outer call after `unsafe do ... end`).
    let item = parse_item(scoped).expect("parse scoped");
    assert!(symbol_refs(&item).contains(&SymbolRef { name: "helper".into(), kind: SymbolRefKind::Calls }));
}

#[test]
fn adapter_compact_record_compat_and_rename() {
    let adapter = SalAdapter::new();
    let contract = |src: &str| {
        adapter
            .parse_symbol(src)
            .unwrap_or_else(|e| panic!("parse {src}: {e}"))
            .contract
            .expect("contract")
    };

    let r_plain = contract("record Vec2\n  x: Int\n  y: Int\nend\n");
    let r_compact = contract("compact record Vec2\n  x: Int\n  y: Int\nend\n");
    let r_must = contract("must record Vec2\n  x: Int\n  y: Int\nend\n");
    let r_must_compact = contract("must compact record Vec2\n  x: Int\n  y: Int\nend\n");
    let r_compact_must = contract("compact must record Vec2\n  x: Int\n  y: Int\nend\n");
    assert_eq!(adapter.classify_compat(&r_plain, &r_compact), CompatClass::Breaking);
    assert_eq!(adapter.classify_compat(&r_must, &r_must_compact), CompatClass::Breaking);
    assert_eq!(adapter.classify_compat(&r_must_compact, &r_compact_must), CompatClass::Identical);

    let src = "\
public compact record Vec2
  x: Int
  y: Int
end

private compact record Boxed
  v: Vec2
end

must compact record OwnVec
  v: Vec2
end

compact must record OwnVec2
  v: Vec2
end
";
    let (renamed, count) = adapter
        .rename_symbol_body("sal", src, "Vec2", "Point2", true)
        .expect("rename Vec2");
    assert_eq!(count, 4, "renamed:\n{renamed}");
    assert!(renamed.contains("public compact record Point2\n"));
    assert!(renamed.contains("v: Point2\n"));

    let (renamed_own, count_own) = adapter
        .rename_symbol_body("sal", src, "OwnVec", "OwnedVec", true)
        .expect("rename OwnVec");
    assert_eq!(count_own, 1, "renamed:\n{renamed_own}");
    assert!(renamed_own.contains("must compact record OwnedVec\n"));

    let (renamed_own2, count_own2) = adapter
        .rename_symbol_body("sal", src, "OwnVec2", "OwnedVec2", true)
        .expect("rename OwnVec2");
    assert_eq!(count_own2, 1, "renamed:\n{renamed_own2}");
    assert!(renamed_own2.contains("compact must record OwnedVec2\n"));
}

#[test]
fn adapter_phase6_c_abi_parse_compat_refs_and_rename() {
    let adapter = SalAdapter::new();
    let contract = |src: &str| {
        adapter
            .parse_symbol(src)
            .unwrap_or_else(|e| panic!("parse {src}: {e}"))
            .contract
            .expect("contract")
    };

    // Global / thread_local compat
    let g_pub = contract("global var state: Int = 0\n");
    let g_tls = contract("thread_local var state: Int = 0\n");
    let g_priv = contract("private global var state: Int = 0\n");
    assert_eq!(adapter.classify_compat(&g_pub, &g_tls), CompatClass::Breaking);
    assert_eq!(adapter.classify_compat(&g_pub, &g_priv), CompatClass::Breaking);

    // Export compat
    let f_plain = contract("function add(a: Int) returns Int\ndo\n  return a\nend\n");
    let f_export = contract("export \"c_add\" function add(a: Int) returns Int\ndo\n  return a\nend\n");
    assert_eq!(adapter.classify_compat(&f_plain, &f_export), CompatClass::Breaking);

    // Record layout / alignment compat
    let r_plain = contract("record Vec4\n  x: Int\nend\n");
    let r_c = contract("c_layout record Vec4\n  x: Int\nend\n");
    let r_a16 = contract("align(16) record Vec4\n  x: Int\nend\n");
    let r_ca1 = contract("c_layout align(16) record Vec4\n  x: Int\nend\n");
    let r_ca2 = contract("align(16) c_layout record Vec4\n  x: Int\nend\n");
    assert_eq!(adapter.classify_compat(&r_plain, &r_c), CompatClass::Breaking);
    assert_eq!(adapter.classify_compat(&r_plain, &r_a16), CompatClass::Breaking);
    assert_eq!(adapter.classify_compat(&r_ca1, &r_ca2), CompatClass::Identical);

    // Symbol refs on global var
    let g_item = parse_item("global var origin: Vec4 = make_vec()").expect("parse global");
    let refs = symbol_refs(&g_item);
    assert!(refs.contains(&SymbolRef { name: "Vec4".into(), kind: SymbolRefKind::TypeRef }));
    assert!(refs.contains(&SymbolRef { name: "make_vec".into(), kind: SymbolRefKind::Calls }));

    // Snapshot import & symbol indexing
    let src = "\
c_layout align(16) record Vec4
  x: Int
end

align(64) record CacheLine
  v: Vec4
end

global var origin: Vec4 = Vec4(x: 0)

private thread_local var scratch: Vec4 = Vec4(x: 1)

export \"Vec4\" function Vec4_id(v: Vec4) returns Vec4
do
  return v
end
";
    let snap = SalAdapter::import_source("abi.sal", src).expect("import phase6 source");
    let names: Vec<String> = snap.live_symbols().map(|(_, sv)| sv.display_name.clone()).collect();
    assert!(names.contains(&"Vec4".to_string()));
    assert!(names.contains(&"CacheLine".to_string()));
    assert!(names.contains(&"origin".to_string()));
    assert!(names.contains(&"scratch".to_string()));
    assert!(names.contains(&"Vec4_id".to_string()));

    // Rename Vec4 -> Simd4: updates record decl, field type, global/tls type & ctor, fn params/ret,
    // and MUST NOT touch the export string literal `"Vec4"`.
    let (renamed, count) = adapter
        .rename_symbol_body("sal", src, "Vec4", "Simd4", true)
        .expect("rename Vec4");
    assert_eq!(count, 8, "renamed:\n{renamed}");
    assert!(renamed.contains("c_layout align(16) record Simd4\n"));
    assert!(renamed.contains("v: Simd4\n"));
    assert!(renamed.contains("global var origin: Simd4 = Simd4(x: 0)\n"));
    assert!(renamed.contains("private thread_local var scratch: Simd4 = Simd4(x: 1)\n"));
    assert!(renamed.contains("export \"Vec4\" function Vec4_id(v: Simd4) returns Simd4\n"));

    // Rename global var name, thread_local var name, exported function name, align record name
    let (r_g, c_g) = adapter.rename_symbol_body("sal", src, "origin", "zero_vec", true).expect("rename origin");
    assert_eq!(c_g, 1);
    assert!(r_g.contains("global var zero_vec: Vec4 = Vec4(x: 0)\n"));

    let (r_t, c_t) = adapter.rename_symbol_body("sal", src, "scratch", "tls_buf", true).expect("rename scratch");
    assert_eq!(c_t, 1);
    assert!(r_t.contains("private thread_local var tls_buf: Vec4 = Vec4(x: 1)\n"));

    let (r_f, c_f) = adapter.rename_symbol_body("sal", src, "Vec4_id", "identity_vec", true).expect("rename Vec4_id");
    assert_eq!(c_f, 1);
    assert!(r_f.contains("export \"Vec4\" function identity_vec(v: Vec4) returns Vec4\n"));

    let (r_a, c_a) = adapter.rename_symbol_body("sal", src, "CacheLine", "PaddedLine", true).expect("rename CacheLine");
    assert_eq!(c_a, 1);
    assert!(r_a.contains("align(64) record PaddedLine\n"));
}
