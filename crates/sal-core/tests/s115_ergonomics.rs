//! SAL 1.1.5 Ergonomics — frontend & checker tests:
//! - Canonical `var` diagnostic hints & optional `returns Unit`
//! - Unified lexical `use` shorthand (`use stdlib::crypto` and `use stdlib::json as json`)
//! - Built-in & type-namespace UFCS method calls (full English names, MVS & mode safety)
//! - `String + String` concatenation & explicit `$"..."` string interpolation

mod common;

use sal_core::checker::targets::{TargetCompat, analyze_module_targets};
use sal_core::targets::TargetId;
use sal_core::{check_module, parse_module};

#[test]
fn var_diagnostics_recommend_var_and_void_functions_omit_returns_unit() {
    let void_program = "\
extern function logCount(count: Int) effects [ffi]

interface Notifier
  function notify(count: Int) effects [io]
end

function runGreeting(count: Int) effects [ffi]
  var counter = 0
  counter = counter + 1
  let callback = function() effects [ffi] do
    logCount(count)
  end
  callback()
end
";
    common::check_ok(void_program);

    let assign_err = check_module(&parse_module("function f()\n  let counter = 1\n  counter = 2\nend\n").unwrap()).unwrap_err();
    let assign_diag = &assign_err.diagnostics[0];
    assert!(assign_diag.message.contains("declare `var` or `edit`"), "{assign_diag:?}");
    assert!(assign_diag.suggestion.as_deref().unwrap_or_default().contains("`var`"), "{assign_diag:?}");

    let edit_err = check_module(&parse_module(
        "function bump(edit total: Int)\n  total = total + 1\nend\nfunction f()\n  let total = 1\n  bump(edit total)\nend\n",
    ).unwrap()).unwrap_err();
    assert!(edit_err.diagnostics[0].suggestion.as_deref().unwrap_or_default().contains("`var`"));
    assert!(!edit_err.diagnostics[0].suggestion.as_deref().unwrap_or_default().contains("let mut"));

    let array_err = check_module(&parse_module(
        "function f()\n  let values = [1, 2]\n  arraySet(edit values, 0, 9)\nend\n",
    ).unwrap()).unwrap_err();
    assert!(array_err.diagnostics[0].suggestion.as_deref().unwrap_or_default().contains("`var`"));
    assert!(!array_err.diagnostics[0].suggestion.as_deref().unwrap_or_default().contains("let mut"));
}

#[test]
fn use_opens_namespaces_and_aliases_prefixes_cleanly() {
    let source = "\
namespace stdlib.crypto
  public unit Rounds: Int

  public record KeyPair
    version: Int
  end

  public choice CipherSuite
    PostQuantumStrict
    HybridCompat
  end

  public function createKeyPair() returns KeyPair
    return KeyPair(version: 1)
  end

  public function keyVersion(keyPair: KeyPair) returns Int
    return keyPair.version
  end

  public function suiteCode(suite: CipherSuite) returns Int
    match suite
      case PostQuantumStrict
        return 10
      case HybridCompat
        return 20
    end
  end
end

namespace stdlib.json
  public unit Depth: Int

  public record Document
    count: Int
  end

  public choice Token
    Empty
    Text(value: String)
  end

  public function createDocument() returns Document
    return Document(count: 0)
  end

  public function inspectToken(token: Token) returns Int
    match token
      case Empty
        return 0
      case Text(_)
        return 1
    end
  end
end

use stdlib::crypto
use stdlib::json as json
use stdlib.json as jsonDot

function exerciseUses(use: Int) returns Int
  let keyPair: KeyPair = createKeyPair()
  let suite: CipherSuite = PostQuantumStrict
  let altSuite: CipherSuite = CipherSuite::HybridCompat
  let rounds: Rounds = 4 Rounds
  let suiteScore = match suite
    case PostQuantumStrict
      suiteCode(altSuite)
    case HybridCompat
      0
  end

  let document: json::Document = json::createDocument()
  let token: jsonDot::Token = jsonDot::Token::Empty
  let depth: json::Depth = 3 json::Depth
  let count = match token
    case json::Token::Empty
      document.count
    case json::Token::Text(_)
      1
  end
  return keyPair.keyVersion() + suiteScore + (rounds as Int) + count + jsonDot::inspectToken(token) + (depth as Int) + use
end
";
    common::check_ok(source);
}

#[test]
fn use_rejects_ambiguity_duplicates_self_alias_and_collisions() {
    let ambiguous = "namespace stdlib.alpha\n  public function compute() returns Int\n    return 1\n  end\nend\n\
        namespace stdlib.beta\n  public function compute() returns Int\n    return 2\n  end\nend\n\
        use stdlib::alpha\nuse stdlib::beta\nfunction bad() returns Int\n  return compute()\nend\n";
    let err = check_module(&parse_module(ambiguous).expect("parse ambiguous")).unwrap_err();
    assert!(err.diagnostics[0].message.contains("ambiguous unqualified name `compute`"), "{err:?}");
    assert!(err.diagnostics[0].message.contains("stdlib::alpha") && err.diagnostics[0].message.contains("stdlib::beta"));

    let dup = "use stdlib::json as json\nuse stdlib::text as json\nfunction f() returns Int\n  return 0\nend\n";
    let err = check_module(&parse_module(dup).expect("parse duplicate")).unwrap_err();
    assert!(err.diagnostics[0].message.contains("duplicate namespace alias `json`"), "{err:?}");

    let err = parse_module("use json as json\nfunction f() returns Int\n  return 0\nend\n").unwrap_err();
    assert!(err.message.contains("cannot alias itself"), "{err}");

    let coll = "namespace json\n  public function empty() returns Int\n    return 0\n  end\nend\nuse stdlib::json as json\n";
    let err = check_module(&parse_module(coll).expect("parse collision")).unwrap_err();
    assert!(err.diagnostics[0].message.contains("collides with existing namespace `json`"), "{err:?}");

    let err = parse_module("public use stdlib::json as json\n").unwrap_err();
    assert!(err.message.contains("cannot be marked `public` or `private`"), "{err}");

    // `pretty_print_module` preserves `use` items verbatim and is idempotent.
    let fmt_src = "use stdlib::crypto\nuse stdlib::json as json\n\nfunction build() returns Int effects none\ndo\n  return 1\nend\n";
    let first_mod = parse_module(fmt_src).expect("parse fmt_src");
    let once = sal_core::pretty_print_module(&first_mod);
    assert!(once.contains("use stdlib::crypto\nuse stdlib::json as json\n"), "{once}");
    let reparsed = parse_module(&once).expect("reparse formatted");
    assert!(first_mod.eq_ignoring_spans(&reparsed));
    assert_eq!(sal_core::pretty_print_module(&reparsed), once);

    // Multi-file `expand_uses_in_files` keeps `use` strictly file-scoped.
    let stdlib_mod = parse_module("namespace stdlib.alpha\n  public function value() returns Int\n    return 10\n  end\nend\n\
        namespace stdlib.beta\n  public function value() returns Int\n    return 20\n  end\nend\n").expect("stdlib");
    let file_a = parse_module("use stdlib::alpha\nuse stdlib::beta as beta\nfunction fromA() returns Int\n  return value() + beta::value()\nend\n").expect("file_a");
    let file_b = parse_module("use stdlib::beta as beta\nfunction fromB() returns Int\n  return beta::value()\nend\n").expect("file_b");
    let merged = sal_core::expand_uses_in_files(&[stdlib_mod, file_a, file_b]).expect("expand files");
    check_module(&merged).expect("check merged");
}

#[test]
fn builtin_methods_use_full_english_names_and_enforce_effects() {
    let source = "\
function exerciseBuiltins(message: String) returns Int effects [alloc]
  var values: List<Int> = listNew()
  let _ = values.push(10)
  let _ = values.push(20)
  let first = values.get(0)
  let _ = values.set(1, 30)
  let window = values.slice()
  let sub = window.subSlice(0, 1)
  let windowLength = sub.length() + window.get(0)

  var table: Map<Int, Int> = mapNew()
  let _ = table.set(1, 42)
  let hasOne = table.contains(1)
  let mapSize = table.length() + table.get(1)
  let _ = table.remove(1)

  var uniqueItems: Set<Int> = setNew()
  let _ = uniqueItems.insert(7)
  let hasSeven = uniqueItems.contains(7)
  let setSize = uniqueItems.length()
  let _ = uniqueItems.remove(7)

  var queue: Queue<Int> = queueNew()
  let _ = queue.push(5)
  let head = queue.peek()
  let popped = queue.pop()
  let queueSize = queue.length()

  var buffer = bytesNew()
  let _ = buffer.push(65 as UInt8)
  let _ = buffer.set(0, 66 as UInt8)
  let byteZero = buffer.get(0) as Int
  let rawBytes = message.toBytes()
  let _ = buffer.append(rawBytes)
  let textCopy = buffer.slice(0, 1).toString()

  let combined = message.concat(textCopy)
  let textLength = combined.length() + message.slice(0, 1).length()

  var fixed = [1, 2, 3]
  fixed.set(0, 9)
  let fixedTotal = fixed.length() + fixed.get(0)

  let optional: Option<Int> = Some(first)
  let unwrapped = if optional.isSome()
    optional.unwrapOr(0)
  else
    0
  end

  let flag = if hasOne and hasSeven
    1
  else
    0
  end
  return windowLength + mapSize + setSize + head + popped + queueSize + byteZero + textLength + fixedTotal + unwrapped + flag
end
";
    common::check_ok(source);

    common::check_err(
        "function bad(message: String) returns String\n  return message.concat(\"!\")\nend\n",
        "effect violation",
    );

    common::check_err(
        "function bad(message: String) returns Int\n  return message.len()\nend\n",
        "cannot call method `len` on type `String`",
    );
}

#[test]
fn ufcs_methods_work_with_use_and_enforce_mvs_modes_and_visibility() {
    let source = "\
namespace stdlib.json
  public record Document
    entries: Int
  end

  public function createDocument() returns Document
    return Document(entries: 0)
  end

  public function addString(edit document: Document, key: String, value: String) effects [alloc]
    let combined = key + value
    document.entries = document.entries + combined.length()
  end

  public function entryCount(document: Document) returns Int
    return document.entries
  end

  public function mergeFrom(edit target: Document, source: Document)
    target.entries = target.entries + source.entries
  end

  public function finish(take document: Document) returns Int
    return document.entries
  end

  private function secretHelper(document: Document) returns Int
    return document.entries
  end
end

use stdlib::json as json

function buildPayload() returns Int effects [alloc]
  var document = json::createDocument()
  document.addString(\"name\", \"SAL\")
  let other = json::createDocument()
  document.mergeFrom(other)
  let total = document.entryCount()
  return total + json::finish(take document)
end
";
    let module = parse_module(source).expect("parse UFCS module");
    check_module(&module).expect("check UFCS module");
    let report = analyze_module_targets(&module);
    let build_target = report.functions.get("buildPayload").expect("buildPayload target report");
    assert_eq!(build_target.targets.get(&TargetId::Native), Some(&TargetCompat::Compatible), "{build_target:?}");

    common::check_err(
        &format!(
            "{source}\nfunction badImmutable() effects [alloc]\n  let document = json::createDocument()\n  document.addString(\"k\", \"v\")\nend\n"
        ),
        "cannot call mutating method `addString` on immutable value; declare it `var` or `edit`",
    );
    common::check_err(
        &format!(
            "{source}\nfunction badTemporary() effects [alloc]\n  json::createDocument().addString(\"k\", \"v\")\nend\n"
        ),
        "cannot call mutating method `addString` on immutable value; declare it `var` or `edit`",
    );
    common::check_err(
        &format!(
            "{source}\nfunction badAliasing()\n  var document = json::createDocument()\n  document.mergeFrom(document)\nend\n"
        ),
        "alias",
    );
    common::check_err(
        &format!(
            "{source}\nfunction badImplicitTake() returns Int\n  var document = json::createDocument()\n  return document.finish()\nend\n"
        ),
        "consumes its receiver",
    );
    common::check_err(
        &format!(
            "{source}\nfunction badPrivate() returns Int\n  let document = json::createDocument()\n  return document.secretHelper()\nend\n"
        ),
        "is private to namespace `stdlib.json`",
    );
}

#[test]
fn builtin_method_mvs_guards_reject_immutable_arrays_readonly_lists_and_live_slices() {
    common::check_err(
        "function badImmutableArray()\n  let fixed = [1, 2, 3]\n  fixed.set(0, 9)\nend\n",
        "cannot call mutating method `set` on immutable value; declare it `var` or `edit`",
    );
    common::check_err(
        "function badReadOnlyList(values: List<Int>) returns Int effects [alloc]\n  return values.push(1)\nend\n",
        "cannot mutate read-only `values: List<Int>`",
    );
    common::check_err(
        "function badLiveSlice() returns Int effects [alloc]\n  var values: List<Int> = listNew()\n  let _ = values.push(1)\n  let window = values.slice()\n  let _ = values.push(2)\n  return window.get(0)\nend\n",
        "while slice `window` borrows it",
    );
}

#[test]
fn string_concat_and_explicit_interpolation_preserve_plain_strings_and_enforce_rules() {
    let source = "\
namespace stdlib.labels
  public function tag(label: String) returns String effects [alloc]
    return \"[\" + label + \"]\"
  end
end

use stdlib::labels as labels

function plainJsonStaysPure() returns String
  return \"{\\\"key\\\": 1, \\\"nested\\\": {\\\"ok\\\": true}}\"
end

function formatBanner(name: String, role: String) returns String effects [alloc]
  let greeting = \"hello \" + name
  let tagged = $\"{{banner}} {greeting}, role = {labels::tag(role)}, nested = {$\"({role})\"}\"
  let quoted = $\"literal braces {{}} and quote \\\"{name}\\\"\"
  return tagged + \" | \" + quoted
end
";
    common::check_ok(source);

    common::check_err(
        "function badPureConcat(left: String, right: String) returns String\n  return left + right\nend\n",
        "cannot concatenate `String` with `+` (requires `[alloc]`)",
    );
    common::check_err(
        "function badPureInterp(name: String) returns String\n  return $\"hello {name}\"\nend\n",
        "cannot concatenate `String` with `+` (requires `[alloc]`)",
    );
    common::check_err(
        "function badInterpType(count: Int) returns String effects [alloc]\n  return $\"count = {count}\"\nend\n",
        "cannot apply `+` to mismatched types `String` and `Int`",
    );
    common::check_err(
        "function badSoloInterp(count: Int) returns String effects [alloc]\n  return $\"{count}\"\nend\n",
        "cannot apply `+` to mismatched types `String` and `Int`",
    );
    common::check_err(
        "function badSecretConcat(token: Secret<String>) returns String effects [alloc]\n  return \"Bearer \" + token\nend\n",
        "cannot apply `+` to mismatched types",
    );

    assert!(parse_module("function f() returns String\n  return $\"empty {}\"\nend\n").unwrap_err().message.contains("empty interpolation"));
    assert!(parse_module("function f() returns String\n  return $\"lone }\"\nend\n").unwrap_err().message.contains("unmatched `}`"));
    assert!(parse_module("function f() returns String\n  return $\"unclosed {name\nend\n").unwrap_err().message.contains("unterminated interpolation"));
    assert!(parse_module("function f() returns String\n  return $\"unclosed {name\"\nend\n").is_err());
}

#[test]
fn same_file_ufcs_and_for_each_enforce_mvs_modes_and_types() {
    let ok = "\
namespace stdlib.json
  public record Document
    entries: Int
  end
  public function createDocument() returns Document
    return Document(entries: 0)
  end
end
use stdlib::json as json
private function setField(edit document: json::Document, delta: Int)
  document.entries = document.entries + delta
end
function runAll() returns Int effects [alloc]
  var document = json::createDocument()
  var sum = 0
  for target in [\"#comments\", \"#imports\", \"#declarations\"]
    document.setField(target.length())
  end
  var nums: List<Int> = listNew()
  let _ = nums.push(10)
  for n in nums
    sum = sum + n
  end
  for x in nums.asSlice()
    sum = sum + x
  end
  return sum + document.entries
end
";
    common::check_ok(ok);
}
