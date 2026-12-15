//! SAL 1.1.7 Step 1 — Same-file / current-namespace UFCS checker tests.

mod common;

use sal_core::checker::targets::{TargetCompat, analyze_module_targets};
use sal_core::targets::TargetId;
use sal_core::{check_module, parse_module};

const UFCS_BASE: &str = r#"
namespace stdlib.json
  public record Document
    entries: Int
  end
  public function createDocument() returns Document
    return Document(entries: 0)
  end
end
use stdlib::json as json
record Counter
  value: Int
end
private function addToCounter(edit counter: Counter, delta: Int)
  counter.value = counter.value + delta
end
private function setField(edit document: json::Document, key: String, value: String) effects [alloc]
  let pair = $"{key}={value}"
  document.entries = document.entries + pair.length()
end
private function mergeDocs(edit target: json::Document, source: json::Document)
  target.entries = target.entries + source.entries
end
private function consumeDoc(take document: json::Document) returns Int
  return document.entries
end
private function peekDoc(document: json::Document) returns Int
  return document.entries
end
private function doubleInt(n: Int) returns Int
  return n * 2
end
function runDemo() returns Int effects [alloc]
  var counter = Counter(value: 2)
  counter.addToCounter(3)
  var document = json::createDocument()
  document.setField("mode", "fast")
  let extra = json::createDocument()
  document.mergeDocs(extra)
  return counter.value.doubleInt() + document.peekDoc()
end
"#;

#[test]
fn same_file_ufcs_works_and_enforces_mutability_aliasing_take_effects_and_param0() {
    let module = parse_module(UFCS_BASE).expect("parse");
    check_module(&module).expect("check");
    let report = analyze_module_targets(&module);
    let run = report.functions.get("runDemo").expect("runDemo report");
    assert_eq!(run.targets.get(&TargetId::Native), Some(&TargetCompat::Compatible), "{run:?}");

    common::check_ok(r#"
namespace stdlib.json
  public record Document
    entries: Int
  end
  public function createDocument() returns Document
    return Document(entries: 0)
  end
end
namespace app.worker
  use stdlib::json as json
  private function setField(edit doc: json::Document, count: Int)
    doc.entries = doc.entries + count
  end
  public function execute() returns Int
    var doc = json::createDocument()
    doc.setField(7)
    return doc.entries
  end
end
"#);

    common::check_err(
        &format!("{UFCS_BASE}\nfunction badImm() effects [alloc]\n  let d = json::createDocument()\n  d.setField(\"a\", \"b\")\nend\n"),
        "cannot call mutating method `setField` on immutable value; declare it `var` or `edit`",
    );
    common::check_err(
        &format!("{UFCS_BASE}\nfunction badLocalImm()\n  let c = Counter(value: 1)\n  c.addToCounter(2)\nend\n"),
        "cannot call mutating method `addToCounter` on immutable value; declare it `var` or `edit`",
    );
    common::check_err(
        &format!("{UFCS_BASE}\nfunction badAlias()\n  var d = json::createDocument()\n  d.mergeDocs(d)\nend\n"),
        "alias",
    );
    common::check_err(
        &format!("{UFCS_BASE}\nfunction badTake() returns Int\n  var d = json::createDocument()\n  return d.consumeDoc()\nend\n"),
        "consumes its receiver",
    );
    common::check_err(
        &format!("{UFCS_BASE}\nfunction badParam0() returns Int\n  let d = json::createDocument()\n  return d.doubleInt()\nend\n"),
        "cannot call method `doubleInt` on type",
    );
    common::check_err(
        &format!("{UFCS_BASE}\nfunction badPure()\n  var d = json::createDocument()\n  d.setField(\"a\", \"b\")\nend\n"),
        "effect",
    );
}
