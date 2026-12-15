//! SAL 1.1.5 first-class `Item::Use` round-trip tests in `sal-sace`:
//! importing, projecting, and scoped validation across multiple containers.

use sace_engine::LanguageAdapter;
use sace_model::ContainerId;
use sal_sace::SalAdapter;
use std::collections::{BTreeMap, BTreeSet};

const STDLIB_CRYPTO: &str = "\
namespace stdlib.crypto
  public record KeyRing
    version: Int
  end

  public choice CryptoPolicy
    PostQuantumStrict
    HybridCompat
  end

  public function createKeyRing() returns KeyRing
    return KeyRing(version: 7)
  end

  public function policyCode(policy: CryptoPolicy) returns Int
    match policy
      case PostQuantumStrict
        return 1
      case HybridCompat
        return 2
    end
  end
end
";

const STDLIB_JSON: &str = "\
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
end
";

const VAULT_EXAMPLE: &str = "\
use stdlib::crypto
use stdlib::json as json

function runVault() returns Int effects [alloc]
  let ring: KeyRing = createKeyRing()
  let policy: CryptoPolicy = CryptoPolicy::PostQuantumStrict
  var document = json::createDocument()
  document.addString(\"suite\", \"mlkem\")
  return ring.version + policyCode(policy) + document.entryCount()
end
";

const SECOND_EXAMPLE: &str = "\
use stdlib::crypto
use stdlib::json as json

function runOther() returns Int
  let ring: KeyRing = createKeyRing()
  let document = json::createDocument()
  return ring.version + document.entryCount()
end
";

#[test]
fn sace_import_project_and_scoped_validate_preserve_first_class_use_items() {
    let mut files = BTreeMap::new();
    files.insert("stdlib/crypto.sal".to_string(), STDLIB_CRYPTO.to_string());
    files.insert("stdlib/json.sal".to_string(), STDLIB_JSON.to_string());
    files.insert("examples/vault.sal".to_string(), VAULT_EXAMPLE.to_string());
    files.insert("examples/other.sal".to_string(), SECOND_EXAMPLE.to_string());

    let snapshot = SalAdapter::import_map(&files).expect("import multi-file snapshot with use");
    let adapter = SalAdapter::new();

    // Projecting `examples/vault.sal` preserves both `use` lines verbatim at the top.
    let ctr_id: ContainerId = "ctr:examples/vault.sal".to_string();
    let projected = adapter
        .project_container(&snapshot, &ctr_id)
        .expect("project vault container");
    let text = projected
        .files
        .get("examples/vault.sal")
        .expect("projected vault text");
    assert!(
        text.starts_with("use stdlib::crypto\nuse stdlib::json as json\n\n"),
        "projected file lost `use` headers:\n{text}"
    );

    // Re-parsing the projected file keeps the exact same AST.
    let orig_mod = sal_core::parse_module(VAULT_EXAMPLE).expect("parse original");
    let proj_mod = sal_core::parse_module(text).expect("parse projected");
    assert!(orig_mod.eq_ignoring_spans(&proj_mod));

    // Scoped validation of both `examples/vault.sal` and `examples/other.sal` passes cleanly.
    let to_check: BTreeSet<String> = snapshot
        .containers
        .get(&ctr_id)
        .expect("vault container")
        .members
        .iter()
        .chain(
            snapshot
                .containers
                .get("ctr:examples/other.sal")
                .expect("other container")
                .members
                .iter(),
        )
        .cloned()
        .collect();
    adapter
        .validate_scoped(&snapshot, &to_check)
        .expect("scoped validation with cross-container use + UFCS must succeed");
}
