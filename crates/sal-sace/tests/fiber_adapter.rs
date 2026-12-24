//! The adapter imports, validates and projects concurrent `.sal` files.

use sace_engine::LanguageAdapter;
use sace_model::{Snapshot, SymbolId};
use sal_sace::{SalAdapter, SalStore};
use std::collections::{BTreeMap, BTreeSet};

const MODULE: &str = "\
namespace stdlib.concurrent
  extern function sal_rt_scope_enter() returns Int effects [concurrent]

  extern function sal_rt_scope_exit(scope: Int) returns Int effects [concurrent]

  must record Scope
    handle: Int
  end

  must record ChannelReceiver<item>
    handle: Int
  end

  must record ChannelSender<item>
    handle: Int
  end

  function scopeExit(take handle: Scope) returns Int effects [concurrent]
  do
    let Scope(handle: scope) = take handle
    return sal_rt_scope_exit(scope)
  end
end
";

const PROGRAM: &str = "\
use stdlib::concurrent

function limit() returns Int
do
  return 20
end

function wait(edit numbers: ChannelReceiver<Int>, edit texts: ChannelSender<String>) returns Int
  effects [alloc, concurrent]
do
  scope workers do
    spawn(edit workers) do
      let most = limit()
    end
    select
      case recv(edit numbers) => limit
        return limit
      case send(edit texts, \"ready\")
      case after(limit())
        return 1
      case cancelled
      case closed
    end
  end
  return 0
end
";

fn files() -> BTreeMap<String, String> {
    BTreeMap::from([
        ("stdlib/concurrent/types.sal".to_string(), MODULE.to_string()),
        ("wait.sal".to_string(), PROGRAM.to_string()),
    ])
}

fn validate(snapshot: &Snapshot) -> Result<(), String> {
    let all: BTreeSet<SymbolId> = snapshot.live_symbols().map(|(id, _)| id.clone()).collect();
    SalAdapter.validate_scoped(snapshot, &all).map_err(|error| format!("{error:?}"))
}

#[test]
fn concurrent_files_import_validate_and_come_back() {
    let snapshot = SalAdapter::import_map(&files()).expect("import");
    assert_eq!(validate(&snapshot), Ok(()));
    let store = SalStore::from_snapshot(snapshot).expect("store");
    let projected = store.project_container(&"ctr:wait.sal".to_string()).expect("project");
    let text = &projected.files["wait.sal"];
    for line in PROGRAM.lines().filter(|line| line.starts_with("    ")) {
        assert!(text.contains(&format!("{line}\n")), "line `{line}` is not in:\n{text}");
    }
    let mut again = files();
    again.insert("wait.sal".to_string(), text.clone());
    assert_eq!(validate(&SalAdapter::import_map(&again).expect("import of the projection")), Ok(()));
}

#[test]
fn calls_inside_fiber_statements_are_references() {
    let snapshot = SalAdapter::import_map(&files()).expect("import");
    let limit = snapshot.live_symbols().find(|(_, one)| one.display_name == "limit").map(|(id, _)| id.clone());
    let limit = limit.expect("limit exists");
    let callers = SalStore::from_snapshot(snapshot).expect("store").get_callers(&limit);
    assert_eq!(callers.len(), 1, "{callers:?}");
}

#[test]
fn a_missing_effect_is_still_rejected() {
    let mut wrong = files();
    wrong.insert("wait.sal".to_string(), PROGRAM.replace("[alloc, concurrent]", "[alloc]"));
    let error = SalAdapter::import_map(&wrong).and_then(|snapshot| validate(&snapshot)).expect_err("no `concurrent`");
    assert!(error.contains("missing effects [concurrent]"), "{error}");
}
