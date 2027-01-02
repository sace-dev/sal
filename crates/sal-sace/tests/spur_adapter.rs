//! Unit tests for the native Spur (`.spur`) SACE language adapter.

use sace_engine::LanguageAdapter;
use sal_sace::{SPUR_LANGUAGE, SalAdapter, SpurAdapter, spur_adapter_with_checker};

#[test]
fn spur_adapter_parses_individual_symbols_and_roundtrips_byte_exact() {
    let src = "\
namespace pkg.manifest
  use types::span

  choice ManifestTarget
    MtNative
    MtWasm
  end

  record PackageManifest
    name: String
    target: ManifestTarget
  end

  function manifestFileName() returns String
  do
    return \"spur.manifest.json\"
  end
end
";

    let adapter = SpurAdapter::new();
    assert_eq!(adapter.language(), SPUR_LANGUAGE);
    assert_eq!(
        adapter.language_for_path("pkg/manifest.spur").as_deref(),
        Some("spur")
    );
    assert_eq!(adapter.language_for_path("pkg/manifest.sal"), None);
    assert_eq!(
        SalAdapter::new()
            .language_for_path("pkg/manifest.sal")
            .as_deref(),
        Some("sal")
    );
    assert_eq!(SalAdapter::new().language_for_path("pkg/manifest.spur"), None);

    let snap = SpurAdapter::import_source("pkg/manifest.spur", src)
        .expect("import .spur source");
    let ctr = snap
        .containers
        .get("ctr:pkg/manifest.spur")
        .expect("container");
    assert_eq!(ctr.language, "spur");

    let kinds: Vec<(&str, &str)> = ctr
        .members
        .iter()
        .map(|id| {
            let sv = snap.symbols.get(id).expect("member symbol");
            assert_eq!(sv.language, "spur");
            assert!(
                id.starts_with("spur:"),
                "expected spur: symbol id prefix, got {id}"
            );
            (sv.kind.as_str(), sv.display_name.as_str())
        })
        .collect();

    assert_eq!(
        kinds,
        vec![
            ("use", "pkg::manifest::types::span"),
            ("choice", "pkg::manifest::ManifestTarget"),
            ("record", "pkg::manifest::PackageManifest"),
            ("fn", "pkg::manifest::manifestFileName"),
        ]
    );

    let projected = adapter
        .project_container(&snap, &"ctr:pkg/manifest.spur".to_string())
        .expect("project .spur container");
    assert_eq!(
        projected.files.get("pkg/manifest.spur").map(String::as_str),
        Some(src),
        "projected .spur bytes must match input byte-for-byte"
    );

    assert!(spur_adapter_with_checker(None).is_some());
    assert!(spur_adapter_with_checker(Some("embedded")).is_some());
    assert!(spur_adapter_with_checker(Some("project")).is_some());
    assert!(spur_adapter_with_checker(Some("bogus")).is_none());
}

#[test]
fn spur_adapter_supports_batch_a_b_and_c_syntax_roundtrip_byte_exact() {
    let src = "\
namespace demo::syntax
  use stdlib::io

  type Numbers = List<Int>

  flags AccessMask: UInt32
    Read = 1
    Write = 2
    ReadWrite = 3
  end

  must choice LinearResult
    Ok(value: Int)
    Err(code: Int)
  end

  must record Token
    id: Int
  end

  extern \"c_open_file\" unsafe function openRaw(path: String) returns Int effects [ffi, fs, proc]

  function id<t>(value: t) returns t
  do
    return value
  end

  function exercise(take tok: Token, mask: AccessMask) returns Int
    effects [alloc, io, log, net, hw, ffi, concurrent, fs, proc]
    guarantees alloc = 0, rc = 0,
      locks = 0
    guarantees no_recursion, static_scratch <= 256, deterministic
  do
    let moved = take tok
    var cur = take moved
    let Token(id: tid) = take cur
    let same = id<Int>(tid)
    var acc = 0
    for i in 0..=3
      acc = acc + i
    end
    defer do
      acc = acc + 1
    end
    match same
      case 0
        return AccessMask::Read as Int
      else
        return acc
    end
  end

  test \"batch syntax smoke\" effects [alloc, fs, proc]
  do
    let v = id<Int>(1)
    assert(v == 1)
  end
end
";

    let adapter = SpurAdapter::new();
    let snap = SpurAdapter::import_source("demo/syntax.spur", src)
        .expect("import Batch A/B/C .spur source");
    let ctr_id = "ctr:demo/syntax.spur".to_string();
    let ctr = snap.containers.get(&ctr_id).expect("container");

    let kinds: Vec<(&str, &str)> = ctr
        .members
        .iter()
        .map(|id| {
            let sv = snap.symbols.get(id).expect("symbol");
            adapter
                .parse_symbol(&sv.body)
                .unwrap_or_else(|e| panic!("parse_symbol failed for {id}: {e}"));
            (sv.kind.as_str(), sv.display_name.as_str())
        })
        .collect();

    assert_eq!(
        kinds,
        vec![
            ("use", "demo::syntax::stdlib::io"),
            ("type_alias", "demo::syntax::Numbers"),
            ("flags", "demo::syntax::AccessMask"),
            ("must_choice", "demo::syntax::LinearResult"),
            ("must_record", "demo::syntax::Token"),
            ("extern_fn", "demo::syntax::openRaw"),
            ("fn", "demo::syntax::id"),
            ("fn", "demo::syntax::exercise"),
            ("test", "demo::syntax::batch syntax smoke"),
        ]
    );

    let projected = adapter
        .project_container(&snap, &ctr_id)
        .expect("project container");
    assert_eq!(
        projected.files.get("demo/syntax.spur").map(String::as_str),
        Some(src),
        "projected .spur source must match byte-for-byte"
    );

    // Reject `flags ... do` per Batch A canonical syntax.
    let bad_flags = "flags Bad\ndo\n  A = 1\nend\n";
    assert!(SpurAdapter::import_source("bad.spur", bad_flags).is_err());

    // Reject mixed `.` and `::` in `namespace` header.
    let bad_ns = "namespace a::b.c\n  function f() do\n  end\nend\n";
    assert!(SpurAdapter::import_source("bad_ns.spur", bad_ns).is_err());

    // Token-aware rename works inside `namespace a::b`.
    let fn_sv = snap
        .symbols
        .get("spur:value:demo::syntax::exercise")
        .expect("exercise symbol");
    let (renamed, count) = adapter
        .rename_symbol_body("spur", &fn_sv.body, "demo::syntax::id", "demo::syntax::identity", false)
        .expect("rename inside namespace a::b");
    assert_eq!(count, 1);
    assert!(renamed.contains("identity<Int>(tid)"));
}

#[test]
fn spur_adapter_supports_batch_c_part1_generic_values_and_record_patterns() {
    let src = "\
namespace demo::batch_c
  unit Meters: Int

  c_layout record Vec2
    x: Int
    y: Int
  end

  record Point
    horizontal: Int
    vertical: Int
  end

  record Box<item>
    inner: item
    tag: Int
  end

  record Empty
  end

  must record Ticket
    code: Int
    bonus: Int
  end

  type PointAlias = Point
  type Transform = Fn(Int) returns Int

  function id<item>(value: item) returns item
  do
    return value
  end

  function first<left, right>(a: left, b: right) returns left
  do
    let _ = b
    return a
  end

  function applyInt(action: Transform, value: Int) returns Int
  do
    return action(value)
  end

  function applyChecked<f>(action: f, value: Int) returns Int
  do
    let _ = action
    return value
  end

  function makeId<element>() returns Fn(element) returns element
  do
    return id<element>
  end

  export \"c_vec_sum\" function vecSum(v: Vec2) returns Int
  do
    return v.x + v.y
  end

  law unitScale(n: Int)
    requires n >= 0
    ensures ((5 Meters * n) as Int) == 5 * n
    proof lean External.Unit.scale_ok
  end

  function exerciseBatchC(
    point: PointAlias,
    boxed: Box<Option<Point>>,
    empty: Empty,
    take ticket: Ticket,
    items: List<Int>
  ) returns Int
    decreases 1
  do
    let intId = id<Int>
    let pointId = demo::batch_c::id<Point>
    let pickFirst = demo::batch_c::first<Point, String>
    let direct = id<Int>(5)
    let viaLocal = intId(10)
    let viaCallback = applyInt(id<Int>, 12)
    let viaContracted = applyChecked<Fn(x: Int) returns Int requires x > 0>(intId, 7)
    let cmp = if 1 < 2 and 4 > 3 and 2<5 and 6>1
      1
    else
      0
    end
    let cmpArgs = first(1<2, 4>3)
    let _ = cmpArgs
    let _ = pointId(point)
    let _ = pickFirst(point, \"ok\")

    let Point(firstCoord, secondCoord) = point
    let Point(_, kept) = point
    let Point(horizontal:, vertical: renamedY) = point
    let Point(vertical: swappedY, horizontal: renamedX) = point
    let Empty() = empty

    let matched = match point
      case Point(0, 0)
        1000
      case Point(0, offset)
        100 + offset
      case Point(horizontal: 1 | 2, vertical)
        200 + vertical
      case Point(horizontal: 3..=5, vertical: amount) if amount > 0
        300 + amount
      case Point(horizontal:)
        horizontal
      case Point(left, right)
        left * 10 + right
    end

    let nested = match boxed
      case Box(inner: Some(Point(horizontal: 0, vertical)))
        vertical * 10
      case Box(Some(Point(left, right)), tag)
        left + right + tag
      case Box(inner: None, tag)
        tag * 100
    end

    let picked = if let Point(0, vertical) = point
      vertical
    else if let Point(horizontal: 1, vertical) = point
      vertical * 2
    else
      0
    end

    let ticketScore = if let Ticket(code:, bonus:) = ticket
      code * 2 + bonus
    else
      0
    end

    var total = 0
    for item in 0..=3
      invariant total >= 0
      total = total + item
    end
    for elem in items
      invariant total >= 0
      total = total + elem
    end
    defer do
      total = total + 1
    end
    let dist = 5 Meters * 3
    let half = 15 Meters / 3
    return direct + viaLocal + viaCallback + viaContracted + cmp + firstCoord + secondCoord + kept + horizontal + renamedY + swappedY + renamedX + matched + nested + picked + ticketScore + total + (dist as Int) + (half as Int)
  end
end
";

    let adapter = SpurAdapter::new();
    let snap = SpurAdapter::import_source("demo/batch_c.spur", src)
        .expect("import Batch C Part 1 .spur source");
    let ctr_id = "ctr:demo/batch_c.spur".to_string();
    let ctr = snap.containers.get(&ctr_id).expect("container");

    for id in &ctr.members {
        let sv = snap.symbols.get(id).expect("symbol");
        adapter
            .parse_symbol(&sv.body)
            .unwrap_or_else(|e| panic!("parse_symbol failed for {id}: {e}"));
    }

    let projected = adapter
        .project_container(&snap, &ctr_id)
        .expect("project container");
    assert_eq!(
        projected.files.get("demo/batch_c.spur").map(String::as_str),
        Some(src),
        "projected Batch C Part 1 .spur source must match byte-for-byte"
    );

    // Rename works on value-position generic functions (`id<Int>`, `demo::batch_c::id<Point>`)
    // AND their type arguments (`Point` -> `Coord`).
    let fn_sv = snap
        .symbols
        .get("spur:value:demo::batch_c::exerciseBatchC")
        .expect("exerciseBatchC symbol");
    let (renamed_fn, fn_hits) = adapter
        .rename_symbol_body("spur", &fn_sv.body, "demo::batch_c::id", "demo::batch_c::identity", false)
        .expect("rename generic function value");
    assert_eq!(fn_hits, 4);
    assert!(renamed_fn.contains("let intId = identity<Int>"));
    assert!(renamed_fn.contains("let pointId = demo::batch_c::identity<Point>"));
    assert!(renamed_fn.contains("applyInt(identity<Int>, 12)"));
    assert!(renamed_fn.contains("identity<Int>(5)"));

    let (renamed_ty, ty_hits) = adapter
        .rename_symbol_body("spur", &fn_sv.body, "demo::batch_c::Point", "demo::batch_c::Coord", false)
        .expect("rename type inside generic function value");
    assert!(ty_hits >= 2);
    assert!(renamed_ty.contains("demo::batch_c::id<Coord>"));
    assert!(renamed_ty.contains("demo::batch_c::first<Coord, String>"));

    // Mixed positional + named record pattern in `match` is rejected cleanly.
    let bad_mixed = "\
record Point
  x: Int
  y: Int
end
function bad(p: Point) returns Int
do
  match p
    case Point(0, y: 1)
      return 1
    else
      return 0
  end
end
";
    assert!(SpurAdapter::import_source("bad_mixed.spur", bad_mixed).is_err());
}

#[test]
fn spur_adapter_supports_batch_c_part2_var_destructuring_and_compact_removal() {
    let src = "\
namespace demo::batch_c2
  record Point
    x: Int
    y: Int
  end

  record Inner
    a: Int
    b: Int
  end

  record Outer
    inner: Inner
    c: Int
  end

  must record ChannelPair
    left: Int
    right: Int
  end

  function helper(n: Int) returns Int
  do
    return n + 1
  end

  function compact(compact: Int) returns Int
  do
    let compact = compact + 1
    return compact
  end

  function unpackAll(p: Point, o: Outer, take cp: ChannelPair) returns Int
  do
    let ChannelPair(var a, var b) = cp
    var Point(x, y) = p
    let Point(var x:, y:) = p
    let Point(var x:, y) = p
    let Point(x: var px, y: py) = p
    let Outer(Inner(var ia, ib), var oc) = o
    let ChannelPair(var ta, var tb) = take cp
    var Point(var rx, ry) = p
    var Point(_, kept) = p
    let Outer(inner: Inner(a: var na, b: nb), var c:) = o
    let compact = 1
    let fnVal = function(n: Int) returns Int do
      return n * 2
    end
    let helper = fnVal
    let beforeShadow = helper(1)
    let Point(var helper, y: afterVal) = p
    let afterShadow = helper(2)
    return a + b + x + y + px + py + ia + ib + oc + ta + tb + rx + ry + kept + na + nb + c + compact + beforeShadow + afterVal + afterShadow
  end
end
";

    let adapter = SpurAdapter::new();
    let snap = SpurAdapter::import_source("demo/batch_c2.spur", src)
        .expect("import Batch C Part 2 .spur source");
    let ctr_id = "ctr:demo/batch_c2.spur".to_string();
    let ctr = snap.containers.get(&ctr_id).expect("container");

    for id in &ctr.members {
        let sv = snap.symbols.get(id).expect("symbol");
        adapter
            .parse_symbol(&sv.body)
            .unwrap_or_else(|e| panic!("parse_symbol failed for {id}: {e}"));
    }

    let projected = adapter
        .project_container(&snap, &ctr_id)
        .expect("project container");
    assert_eq!(
        projected.files.get("demo/batch_c2.spur").map(String::as_str),
        Some(src),
        "projected Batch C Part 2 .spur source must match byte-for-byte"
    );

    let fn_sv = snap
        .symbols
        .get("spur:value:demo::batch_c2::unpackAll")
        .expect("unpackAll symbol");

    // Renaming `Point` renames every `let Point(...)` and `var Point(...)` destructuring pattern.
    let (renamed_pt, pt_hits) = adapter
        .rename_symbol_body("spur", &fn_sv.body, "demo::batch_c2::Point", "demo::batch_c2::Coord", false)
        .expect("rename Point in destructuring");
    assert_eq!(pt_hits, 8, "renamed_pt:\n{renamed_pt}");
    assert!(renamed_pt.contains("var Coord(x, y) = p"));
    assert!(renamed_pt.contains("let Coord(var x:, y:) = p"));
    assert!(renamed_pt.contains("let Coord(var x:, y) = p"));
    assert!(renamed_pt.contains("let Coord(x: var px, y: py) = p"));
    assert!(renamed_pt.contains("var Coord(var rx, ry) = p"));
    assert!(renamed_pt.contains("var Coord(_, kept) = p"));
    assert!(renamed_pt.contains("let Coord(var helper, y: afterVal) = p"));

    // Renaming nested `Inner` renames both positional and named nested patterns.
    let (renamed_inner, inner_hits) = adapter
        .rename_symbol_body("spur", &fn_sv.body, "demo::batch_c2::Inner", "demo::batch_c2::Core", false)
        .expect("rename nested Inner");
    assert_eq!(inner_hits, 2, "renamed_inner:\n{renamed_inner}");
    assert!(renamed_inner.contains("let Outer(Core(var ia, ib), var oc) = o"));
    assert!(renamed_inner.contains("let Outer(inner: Core(a: var na, b: nb), var c:) = o"));

    // Destructuring `let Point(var helper, ...)` binds non-callable `helper`, unshadowing
    // top-level `helper(2)` while leaving the earlier callable `helper(1)` untouched and
    // never renaming the `var helper` binder itself.
    let (renamed_helper, helper_hits) = adapter
        .rename_symbol_body("spur", &fn_sv.body, "demo::batch_c2::helper", "demo::batch_c2::assist", false)
        .expect("rename helper across var destructuring");
    assert_eq!(helper_hits, 1, "renamed_helper:\n{renamed_helper}");
    assert!(renamed_helper.contains("let beforeShadow = helper(1)"));
    assert!(renamed_helper.contains("let Point(var helper, y: afterVal) = p"));
    assert!(renamed_helper.contains("let afterShadow = assist(2)"));

    // C6: `compact record` is rejected with a clear error while `let compact = 1` parses above.
    for bad in [
        "compact record Bad\n  x: Int\nend\n",
        "must compact record Bad\n  x: Int\nend\n",
        "public compact record Bad\n  x: Int\nend\n",
    ] {
        let err = SpurAdapter::import_source("bad_compact.spur", bad)
            .expect_err(&format!("expected error for:\n{bad}"));
        assert!(err.contains("compact"), "got: {err}");
    }

    // Invalid `var` patterns are rejected.
    for bad in [
        "record Point\n  x: Int\n  y: Int\nend\nfunction f(p: Point) returns Int do\n  let Point(var _, y) = p\n  return y\nend\n",
        "record Point\n  x: Int\n  y: Int\nend\nfunction f(p: Point) returns Int do\n  if let Point(var x, y) = p\n    return x + y\n  end\n  return 0\nend\n",
    ] {
        assert!(SpurAdapter::import_source("bad_var.spur", bad).is_err());
    }
}

#[test]
fn spur_adapter_supports_d_pr1_int_generics_units_chained_cmp_and_finite_floats() {
    let src = "\
namespace demo::d_pr1
  unit Kilograms: FiniteFloat64
  unit Meters: FiniteFloat64
  unit Seconds: FiniteFloat64
  unit DeltaCelsius: FiniteFloat64
  unit Newtons = Kilograms * Meters / Seconds^2
  unit Velocity = Meters / Seconds
  unit Area = Meters^2
  private unit Momentum = Kilograms * Meters / Seconds
  affine unit Celsius: Float64 delta DeltaCelsius
  private affine unit Kelvin: FiniteFloat64 delta DeltaCelsius
  unit SizedVec<n: Int>: Array<FiniteFloat32, n>

  type Vec3<t> = Array<t, 3>
  type Square<n: Int, t> = Matrix<n, n, t>

  record Matrix<rows: Int, cols: Int, t>
    data: Array<t, rows * cols>
    padded: Array<t, rows + 1>
  end

  choice Grid<n: Int, t>
    Dense(cells: Array<t, n>)
    Bordered(cells: Array<t, n + 1>)
  end

  record ContextualNames
    affine: Int
    delta: FiniteFloat32
  end

  function affine(delta: Int) returns Int
  do
    let affine = delta + 1
    return affine
  end

  function helper(v: Int) returns Int
  do
    return v + 1
  end

  function makeMatrix<rows: Int, cols: Int, t>() returns Matrix<rows, cols, t>
  do
    return Matrix<rows, cols, t>(data: [], padded: [])
  end

  function exerciseDPr1(
    v: Meters / Seconds,
    p: Meters * Seconds,
    a: Meters^2,
    g: (Meters / Seconds),
    c: Celsius,
    m: Matrix<3, 4, Float64>,
    x: Int,
    n: Int,
    t: FiniteFloat64,
    s: FiniteFloat32
  ) returns Bool
  do
    let _ = v
    let _ = p
    let _ = a
    let _ = g
    let _ = c
    let _ = m
    let built = makeMatrix<3, 4, Meters>()
    let _ = built
    let fnVal = makeMatrix<3, 4, FiniteFloat64>
    let _ = fnVal
    let casted = (s as FiniteFloat64) + (t as FiniteFloat64)
    let unitCast = casted as (Meters / Seconds)
    let _ = unitCast
    let ctx = ContextualNames(affine: affine(delta: 3), delta: s as FiniteFloat32)
    let _ = ctx
    let ok1 = 0 <= helper(x) < n
    let ok2 = 0 < x <= helper(n) < 100
    let ok3 = 0.0 <= t <= 1.0
    let ok4 = x == n == 0
    return ok1 and ok2 and ok3 and ok4
  end
end
";

    let adapter = SpurAdapter::new();
    let snap = SpurAdapter::import_source("demo/d_pr1.spur", src)
        .expect("import D-PR1 .spur source");
    let ctr_id = "ctr:demo/d_pr1.spur".to_string();
    let ctr = snap.containers.get(&ctr_id).expect("container");

    for id in &ctr.members {
        let sv = snap.symbols.get(id).expect("symbol");
        let parsed = adapter
            .parse_symbol(&sv.body)
            .unwrap_or_else(|e| panic!("parse_symbol failed for {id}: {e}"));
        assert!(parsed.ok, "parse_symbol not ok for {id}: {:?}", parsed.syntax_error);
    }

    let projected = adapter
        .project_container(&snap, &ctr_id)
        .expect("project D-PR1 container");
    assert_eq!(
        projected.files.get("demo/d_pr1.spur").map(String::as_str),
        Some(src),
        "projected D-PR1 .spur source must match byte-for-byte"
    );

    // Dependency refs: Newtons depends on Kilograms, Meters, Seconds; Kelvin depends on DeltaCelsius, NOT FiniteFloat64.
    let newtons = snap.symbols.get("spur:type:demo::d_pr1::Newtons").expect("Newtons");
    assert!(newtons.refs.iter().any(|e| e.to == "spur:type:demo::d_pr1::Kilograms"));
    assert!(newtons.refs.iter().any(|e| e.to == "spur:type:demo::d_pr1::Meters"));
    assert!(newtons.refs.iter().any(|e| e.to == "spur:type:demo::d_pr1::Seconds"));

    let kelvin = snap.symbols.get("spur:type:demo::d_pr1::Kelvin").expect("Kelvin");
    assert!(kelvin.refs.iter().any(|e| e.to == "spur:type:demo::d_pr1::DeltaCelsius"));
    assert!(!kelvin.refs.iter().any(|e| e.to.contains("FiniteFloat64")), "kelvin refs: {:?}", kelvin.refs);

    // Rename `Meters` inside derived unit and inside function type positions/casts/type args.
    let (renamed_newtons, n_hits) = adapter
        .rename_symbol_body("spur", &newtons.body, "demo::d_pr1::Meters", "demo::d_pr1::Metres", false)
        .expect("rename Meters in derived unit");
    assert_eq!(n_hits, 1, "{renamed_newtons}");
    assert!(renamed_newtons.contains("unit Newtons = Kilograms * Metres / Seconds^2"), "{renamed_newtons}");

    let fn_sv = snap.symbols.get("spur:value:demo::d_pr1::exerciseDPr1").expect("exerciseDPr1");
    let (renamed_meters, m_hits) = adapter
        .rename_symbol_body("spur", &fn_sv.body, "demo::d_pr1::Meters", "demo::d_pr1::Metres", false)
        .expect("rename Meters in fn");
    assert_eq!(m_hits, 6, "{renamed_meters}");
    assert!(renamed_meters.contains("v: Metres / Seconds"));
    assert!(renamed_meters.contains("p: Metres * Seconds"));
    assert!(renamed_meters.contains("a: Metres^2"));
    assert!(renamed_meters.contains("g: (Metres / Seconds)"));
    assert!(renamed_meters.contains("makeMatrix<3, 4, Metres>()"));
    assert!(renamed_meters.contains("casted as (Metres / Seconds)"));

    // Rename `Celsius` definition and `DeltaCelsius` reference in `affine unit`.
    let celsius = snap.symbols.get("spur:type:demo::d_pr1::Celsius").expect("Celsius");
    let (renamed_c, c_hits) = adapter
        .rename_symbol_body("spur", &celsius.body, "demo::d_pr1::Celsius", "demo::d_pr1::DegC", true)
        .expect("rename affine unit definition");
    assert_eq!(c_hits, 1, "{renamed_c}");
    assert!(renamed_c.contains("affine unit DegC: Float64 delta DeltaCelsius"), "{renamed_c}");

    let (renamed_dc, dc_hits) = adapter
        .rename_symbol_body("spur", &celsius.body, "demo::d_pr1::DeltaCelsius", "demo::d_pr1::DegCDelta", false)
        .expect("rename delta unit in affine unit");
    assert_eq!(dc_hits, 1, "{renamed_dc}");
    assert!(renamed_dc.contains("affine unit Celsius: Float64 delta DegCDelta"), "{renamed_dc}");

    // Rename `Matrix` across record def, generic type alias, and call/type uses without touching int params.
    let sq = snap.symbols.get("spur:type:demo::d_pr1::Square").expect("Square");
    let (renamed_sq, sq_hits) = adapter
        .rename_symbol_body("spur", &sq.body, "demo::d_pr1::Matrix", "demo::d_pr1::DenseMat", false)
        .expect("rename Matrix in generic type alias");
    assert_eq!(sq_hits, 1, "{renamed_sq}");
    assert!(renamed_sq.contains("type Square<n: Int, t> = DenseMat<n, n, t>"), "{renamed_sq}");

    // Rename contextual function `affine` without touching `affine unit Celsius`.
    let affine_fn = snap.symbols.get("spur:value:demo::d_pr1::affine").expect("affine fn");
    let (renamed_aff_def, aff_def_hits) = adapter
        .rename_symbol_body("spur", &affine_fn.body, "demo::d_pr1::affine", "demo::d_pr1::affineMap", true)
        .expect("rename affine fn def");
    assert_eq!(aff_def_hits, 1, "{renamed_aff_def}");
    assert!(renamed_aff_def.contains("function affineMap(delta: Int)"), "{renamed_aff_def}");

    let (renamed_aff_call, aff_call_hits) = adapter
        .rename_symbol_body("spur", &fn_sv.body, "demo::d_pr1::affine", "demo::d_pr1::affineMap", false)
        .expect("rename affine call");
    assert_eq!(aff_call_hits, 1, "{renamed_aff_call}");
    assert!(renamed_aff_call.contains("ContextualNames(affine: affineMap(delta: 3)"), "{renamed_aff_call}");

    let (untouched_celsius, c_aff_hits) = adapter
        .rename_symbol_body("spur", &celsius.body, "demo::d_pr1::affine", "demo::d_pr1::affineMap", false)
        .expect("affine keyword on unit must not rename");
    assert_eq!(c_aff_hits, 0, "{untouched_celsius}");

    // Rename `helper` inside chained comparisons.
    let (renamed_helper, h_hits) = adapter
        .rename_symbol_body("spur", &fn_sv.body, "demo::d_pr1::helper", "demo::d_pr1::bump", false)
        .expect("rename helper inside chained comparison");
    assert_eq!(h_hits, 2, "{renamed_helper}");
    assert!(renamed_helper.contains("0 <= bump(x) < n"), "{renamed_helper}");
    assert!(renamed_helper.contains("0 < x <= bump(n) < 100"), "{renamed_helper}");

    // Builtin types `FiniteFloat32` and `FiniteFloat64` are NEVER renamed anywhere.
    for builtin in ["FiniteFloat32", "FiniteFloat64"] {
        let (out_fn, hits_fn) = adapter
            .rename_symbol_body("spur", &fn_sv.body, builtin, "CustomFloat", false)
            .expect("rename builtin in fn");
        assert_eq!(hits_fn, 0, "{builtin} must not be renamed in fn:\n{out_fn}");
        let (out_k, hits_k) = adapter
            .rename_symbol_body("spur", &kelvin.body, builtin, "CustomFloat", false)
            .expect("rename builtin in affine unit");
        assert_eq!(hits_k, 0, "{builtin} must not be renamed in unit:\n{out_k}");
    }

    // Invalid D-PR1 forms fail cleanly.
    for bad in [
        "affine unit MissingDelta: Float64\n",
        "function tooLong() returns Bool do\n  return 0 < 1 < 2 < 3 < 4 < 5 < 6 < 7 < 8 < 9 < 10 < 11\nend\n",
        "function zeroArr(a: Array<FiniteFloat32, 0>) returns Int do\n  return 0\nend\n",
    ] {
        assert!(SpurAdapter::import_source("bad_d_pr1.spur", bad).is_err(), "expected error for:\n{bad}");
    }
}

#[test]
fn spur_adapter_supports_d_pr2_must_unit_and_d_pr3_guarantees_branchless() {
    let src = "\
namespace demo::d_pr23
  unit BaseAmount: Decimal<2>
  must unit USD: Decimal<2>
  private must unit EUR: Decimal<2>
  must unit Token<kind>: Decimal<4>
  must unit WrappedBase: BaseAmount

  function settle(take amount: USD, take eur: EUR, take tok: Token<Int>) returns USD
    guarantees branchless
  do
    let _ = eur
    let _ = tok
    let fee = 10 USD
    let _ = fee
    return amount
  end

  function branchless(x: UInt64, y: UInt64) returns UInt64
    guarantees alloc = 0, rc = 0, locks = 0, branchless, deterministic
  do
    let branchless = 1
    let _ = branchless
    return x ^ y
  end

  function callBranchless(x: UInt64, y: UInt64) returns UInt64
    guarantees branchless
  do
    return branchless(x, y)
  end
end
";

    let adapter = SpurAdapter::new();
    let snap = SpurAdapter::import_source("demo/d_pr23.spur", src)
        .expect("import D-PR2/D-PR3 .spur source");
    let ctr_id = "ctr:demo/d_pr23.spur".to_string();
    let ctr = snap.containers.get(&ctr_id).expect("container");

    for id in &ctr.members {
        let sv = snap.symbols.get(id).expect("symbol");
        let parsed = adapter
            .parse_symbol(&sv.body)
            .unwrap_or_else(|e| panic!("parse_symbol failed for {id}: {e}"));
        assert!(parsed.ok, "parse_symbol not ok for {id}: {:?}", parsed.syntax_error);
    }

    let projected = adapter
        .project_container(&snap, &ctr_id)
        .expect("project D-PR2/D-PR3 container");
    assert_eq!(
        projected.files.get("demo/d_pr23.spur").map(String::as_str),
        Some(src),
        "projected D-PR2/D-PR3 .spur source must match byte-for-byte"
    );

    // `must unit` declarations record kind `"must_unit"` and track base-type refs identically to `unit`.
    let usd = snap.symbols.get("spur:type:demo::d_pr23::USD").expect("USD");
    let eur = snap.symbols.get("spur:type:demo::d_pr23::EUR").expect("EUR");
    let tok = snap.symbols.get("spur:type:demo::d_pr23::Token").expect("Token");
    let wrapped = snap.symbols.get("spur:type:demo::d_pr23::WrappedBase").expect("WrappedBase");
    assert_eq!(usd.kind, "must_unit");
    assert_eq!(eur.kind, "must_unit");
    assert_eq!(tok.kind, "must_unit");
    assert_eq!(wrapped.kind, "must_unit");
    assert!(wrapped.refs.iter().any(|e| e.to == "spur:type:demo::d_pr23::BaseAmount"));
    assert!(!usd.refs.iter().any(|e| e.to.contains("Decimal")), "usd refs: {:?}", usd.refs);

    // Rename `must unit` definitions (`USD`, `private must unit EUR`, generic `Token<kind>`) and base type.
    let (renamed_usd_def, usd_def_hits) = adapter
        .rename_symbol_body("spur", &usd.body, "demo::d_pr23::USD", "demo::d_pr23::USDOLLAR", true)
        .expect("rename must unit USD def");
    assert_eq!(usd_def_hits, 1, "{renamed_usd_def}");
    assert!(renamed_usd_def.contains("must unit USDOLLAR: Decimal<2>"), "{renamed_usd_def}");

    let (renamed_eur_def, eur_def_hits) = adapter
        .rename_symbol_body("spur", &eur.body, "demo::d_pr23::EUR", "demo::d_pr23::Euro", true)
        .expect("rename private must unit EUR def");
    assert_eq!(eur_def_hits, 1, "{renamed_eur_def}");
    assert!(renamed_eur_def.contains("private must unit Euro: Decimal<2>"), "{renamed_eur_def}");

    let (renamed_tok_def, tok_def_hits) = adapter
        .rename_symbol_body("spur", &tok.body, "demo::d_pr23::Token", "demo::d_pr23::Asset", true)
        .expect("rename generic must unit Token def");
    assert_eq!(tok_def_hits, 1, "{renamed_tok_def}");
    assert!(renamed_tok_def.contains("must unit Asset<kind>: Decimal<4>"), "{renamed_tok_def}");

    let (renamed_base, base_hits) = adapter
        .rename_symbol_body("spur", &wrapped.body, "demo::d_pr23::BaseAmount", "demo::d_pr23::RootAmount", false)
        .expect("rename base type in must unit");
    assert_eq!(base_hits, 1, "{renamed_base}");
    assert!(renamed_base.contains("must unit WrappedBase: RootAmount"), "{renamed_base}");

    // Rename `USD` references inside `settle` (param type, return type, and postfix unit wrap).
    let settle = snap.symbols.get("spur:value:demo::d_pr23::settle").expect("settle");
    let (renamed_settle, settle_hits) = adapter
        .rename_symbol_body("spur", &settle.body, "demo::d_pr23::USD", "demo::d_pr23::USDOLLAR", false)
        .expect("rename USD in settle");
    assert_eq!(settle_hits, 3, "{renamed_settle}");
    assert!(renamed_settle.contains("take amount: USDOLLAR"), "{renamed_settle}");
    assert!(renamed_settle.contains("returns USDOLLAR"), "{renamed_settle}");
    assert!(renamed_settle.contains("let fee = 10 USDOLLAR"), "{renamed_settle}");

    // Rename contextual function `branchless` without touching `guarantees branchless` or `let branchless = 1`.
    let bl_fn = snap.symbols.get("spur:value:demo::d_pr23::branchless").expect("branchless fn");
    let (renamed_bl_def, bl_def_hits) = adapter
        .rename_symbol_body("spur", &bl_fn.body, "demo::d_pr23::branchless", "demo::d_pr23::ctXor", true)
        .expect("rename branchless fn def");
    assert_eq!(bl_def_hits, 1, "{renamed_bl_def}");
    assert!(renamed_bl_def.contains("function ctXor(x: UInt64, y: UInt64)"), "{renamed_bl_def}");
    assert!(
        renamed_bl_def.contains("guarantees alloc = 0, rc = 0, locks = 0, branchless, deterministic"),
        "{renamed_bl_def}"
    );
    assert!(renamed_bl_def.contains("let branchless = 1"), "{renamed_bl_def}");

    let call_bl = snap.symbols.get("spur:value:demo::d_pr23::callBranchless").expect("callBranchless");
    let (renamed_bl_call, bl_call_hits) = adapter
        .rename_symbol_body("spur", &call_bl.body, "demo::d_pr23::branchless", "demo::d_pr23::ctXor", false)
        .expect("rename branchless call");
    assert_eq!(bl_call_hits, 1, "{renamed_bl_call}");
    assert!(renamed_bl_call.contains("guarantees branchless"), "{renamed_bl_call}");
    assert!(renamed_bl_call.contains("return ctXor(x, y)"), "{renamed_bl_call}");
}
