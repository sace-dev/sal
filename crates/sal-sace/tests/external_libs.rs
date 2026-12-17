//! Integration tests for external `.sal` library resolution and float/GPU builtins in `sal-sace`.

use sace_engine::LanguageAdapter;
use sace_model::SymbolId;
use sal_sace::{SalAdapter, check_scoped_snapshot_with_lib_dirs};
use std::collections::BTreeSet;
use std::path::PathBuf;

fn all_live_ids(snap: &sace_model::Snapshot) -> BTreeSet<SymbolId> {
    snap.live_symbols().map(|(id, _)| id.clone()).collect()
}

#[test]
fn float_math_and_gpu_sample_builtins_validate_cleanly() {
    let src = "\
function shade(u: Float32, v: Float32) returns Float32
  let r = gpuSampleR(u, v)
  let s = f32Sqrt(f32Abs(f32Sin(u) + f32Cos(v)))
  return f32Max(r, f32Min(s, 1.0))
end
";
    let imported = SalAdapter::import_source("shader.sal", src);
    assert!(imported.is_ok(), "import failed: {imported:?}");
    let Ok(snap) = imported else { return };
    let to_check = all_live_ids(&snap);
    let res = SalAdapter.validate_scoped(&snap, &to_check);
    assert!(res.is_ok(), "expected builtins to validate: {res:?}");
}

#[test]
fn external_lib_dirs_resolve_stdlib_and_sal_ui_and_reject_unknowns() {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let root = manifest_dir.parent().and_then(|p| p.parent());
    assert!(root.is_some(), "workspace root missing");
    let Some(root) = root else { return };
    let stdlib_dir = root.join("stdlib");
    let ui_dir = root.join("packages").join("sal-ui");
    if !stdlib_dir.is_dir() || !ui_dir.is_dir() {
        return;
    }
    let src = "\
use sal::ui as ui
use stdlib::text as txt

function makeHud(n: Int64) returns String effects [alloc]
  let label = txt::formatInt64(n)
  var tree = ui::uiTreeNew()
  let root = ui::stack(edit tree, ui::defaultStyle())
  let t = ui::text(edit tree, label, ui::defaultStyle())
  let _ = ui::addChild(edit tree, root, t)
  let frame = ui::frameNew(\"Demo\", tree, root)
  return ui::encodeFrame(frame)
end
";
    let imported = SalAdapter::import_source("app.sal", src);
    assert!(imported.is_ok(), "import failed: {imported:?}");
    let Ok(snap) = imported else { return };
    let to_check = all_live_ids(&snap);

    let empty_res = check_scoped_snapshot_with_lib_dirs(&snap, &to_check, &[]);
    assert!(empty_res.is_err(), "without lib dirs, sal::ui/stdlib::text must fail");

    let ok_res = check_scoped_snapshot_with_lib_dirs(
        &snap,
        &to_check,
        &[stdlib_dir.clone(), ui_dir.clone()],
    );
    assert!(ok_res.is_ok(), "with stdlib + sal-ui lib dirs, must validate: {ok_res:?}");

    let bad_src = "\
use sal::ui as ui
function bad() returns Int
  return ui::definitelyDoesNotExist(1)
end
";
    let bad_imp = SalAdapter::import_source("bad.sal", bad_src);
    assert!(bad_imp.is_ok(), "import bad failed: {bad_imp:?}");
    let Ok(bad_snap) = bad_imp else { return };
    let bad_check = all_live_ids(&bad_snap);
    let bad_res = check_scoped_snapshot_with_lib_dirs(&bad_snap, &bad_check, &[stdlib_dir, ui_dir]);
    assert!(bad_res.is_err(), "unknown symbol must still be rejected");
}
