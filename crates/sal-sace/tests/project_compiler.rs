//! `[adapters.sal] checker = "project"`: the project's compiler decides about code the Stage 0 checker refuses.

#![cfg(unix)]

use sace_engine::{CommitEngine, LanguageAdapter as _, MemoryStore, RouterAdapter};
use sace_model::{Snapshot, SymbolId};
use sal_sace::{SalAdapter, adapter_with_checker, check_scoped_snapshot_with_compiler};
use std::collections::BTreeSet;
use std::os::unix::fs::PermissionsExt as _;
use std::path::{Path, PathBuf};

type TestResult = Result<(), Box<dyn std::error::Error>>;

/// Valid SAL that Stage 0 refuses: `cursor` is assigned after its loop ended, and a loop item is
/// passed to an allocating function.
const VALID: &str = "\
function pieces(text: String) returns List<String>
  effects [alloc]
do
  var out: List<String> = listNew()
  listPush(out, text)
  return out
end

function cursors(rows: List<String>) returns List<String>
  effects [alloc]
do
  var out: List<String> = listNew()
  for row in rows
    var cursor: List<String> = pieces(row)
    for piece in cursor
      listPush(out, piece + \"x\")
    end
    cursor = pieces(row + \"y\")
  end
  return out
end

function grow(edit out: List<String>, text: String)
  effects [alloc]
do
  listPush(out, text + \"!\")
end

function allocating(rows: List<String>) returns List<String>
  effects [alloc]
do
  var out: List<String> = listNew()
  for item in rows
    grow(edit out, item)
  end
  return out
end
";

/// A stand-in compiler in a folder of its own, which is removed with it.
struct StandIn {
    program: PathBuf,
    dir: PathBuf,
}

impl std::ops::Deref for StandIn {
    type Target = Path;

    fn deref(&self) -> &Path {
        &self.program
    }
}

impl Drop for StandIn {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

/// A stand-in compiler that prints `report` and exits with `status`.
fn compiler(name: &str, report: &str, status: u8) -> Result<StandIn, std::io::Error> {
    let dir = std::env::temp_dir().join(format!("sal-sace-compiler-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    std::fs::write(dir.join("report"), report)?;
    let compiler = StandIn { program: dir.join("sal"), dir };
    let (program, dir) = (&compiler.program, &compiler.dir);
    let script = format!("#!/bin/sh\ncat '{}/report' >&2\nexit {status}\n", dir.display());
    std::fs::write(program, script)?;
    std::fs::set_permissions(program, std::fs::Permissions::from_mode(0o755))?;
    Ok(compiler)
}

/// The refused symbols with their line and message.
type Refusals = Vec<(String, u32, String)>;

fn imported() -> Result<Snapshot, Box<dyn std::error::Error>> {
    Ok(SalAdapter::import_source("app.sal", VALID).map_err(|error| format!("{error:?}"))?)
}

fn check(compiler: &Path) -> Result<Refusals, Box<dyn std::error::Error>> {
    let snapshot = imported()?;
    let ids: BTreeSet<SymbolId> = snapshot.live_symbols().map(|(id, _)| id.clone()).collect();
    let refused = check_scoped_snapshot_with_compiler(&snapshot, &ids, compiler).err();
    let mut found = Vec::new();
    for diagnostic in refused.into_iter().flatten() {
        let name = snapshot
            .symbols
            .get(&diagnostic.symbol_id)
            .map_or_else(String::new, |symbol| symbol.display_name.clone());
        found.push((name, diagnostic.line, diagnostic.message));
    }
    Ok(found)
}

#[test]
fn code_the_project_compiler_accepts_is_not_refused() -> TestResult {
    assert_eq!(check(&compiler("accepts", "[]\n", 0)?)?, []);
    Ok(())
}

#[test]
fn the_project_compilers_errors_replace_the_embedded_ones() -> TestResult {
    let snapshot = imported()?;
    let container = snapshot.containers.keys().next().ok_or("container")?;
    let files = SalAdapter.project_container(&snapshot, container)?.files;
    let text = files.get("app.sal").ok_or("app.sal")?;
    let grow = text.find("function grow").ok_or("grow")?;
    let offset = grow + text[grow..].find("listPush").ok_or("grow body")?;
    let line = text[..offset].lines().count();
    let body_line = text[grow..offset].lines().count();
    let report = format!(
        "{{\"code\":3000,\"file\":\"./app.sal\",\"line\":{line},\"message\":\"real problem\",\
         \"severity\":\"error\",\"startOffset\":{offset}}}\n"
    );
    let found = check(&compiler("refuses", &report, 1)?)?;
    assert_eq!(
        found,
        [(
            "grow".to_owned(),
            u32::try_from(body_line)?,
            "real problem".to_owned()
        )]
    );
    Ok(())
}

#[test]
fn without_a_usable_verdict_the_embedded_refusal_stands() -> TestResult {
    let syntax = "{\"code\":2153,\"file\":\"./other.sal\",\"line\":1,\"message\":\"m\",\
                  \"severity\":\"error\",\"startOffset\":0}\n";
    let crashes = compiler("crashes", "", 101)?;
    let elsewhere = compiler("syntax", syntax, 1)?;
    let import = compiler("import", &syntax.replace("2153", "4104"), 1)?;
    for program in [Path::new("/nonexistent/sal"), &crashes, &elsewhere, &import] {
        let found = check(program)?;
        for message in [
            "cannot assign to `cursor` while a `for` loop iterates",
            "cannot pass to allocating `grow` `item` while a `for` loop iterates",
        ] {
            assert!(
                found.iter().any(|(_, _, text)| text.contains(message)),
                "{}: {found:?}",
                program.display()
            );
        }
    }
    Ok(())
}

/// A stand-in compiler with its own shell `body`, and the folder it is in.
fn script(name: &str, body: &str) -> Result<(StandIn, PathBuf), std::io::Error> {
    let compiler = compiler(name, "", 0)?;
    std::fs::write(&compiler.program, format!("#!/bin/sh\n{body}\n"))?;
    let dir = compiler.dir.clone();
    Ok((compiler, dir))
}

/// The embedded refusals are what `program` leaves.
fn assert_embedded_refusal(program: &Path) -> TestResult {
    let found = check(program)?;
    assert!(
        found.iter().any(|(_, _, text)| text.contains("cannot assign to `cursor`")),
        "{}: {found:?}",
        program.display()
    );
    Ok(())
}

#[test]
fn only_a_normal_exit_with_a_located_report_is_a_verdict() -> TestResult {
    let error = |fields: &str| {
        format!("{{\"code\":3000,\"line\":1,\"message\":\"m\",\"severity\":\"error\",{fields}}}\n")
    };
    let elsewhere = error("\"file\":\"./app.sal\",\"startOffset\":0,\"symbol\":\"pieces\"");
    // `pieces` is not checked below, so this report accepts `cursors` when it comes with exit 1.
    let snapshot = imported()?;
    let cursors: BTreeSet<SymbolId> = snapshot
        .live_symbols()
        .filter(|(_, symbol)| symbol.display_name == "cursors")
        .map(|(id, _)| id.clone())
        .collect();
    let accepts = |program: &Path| {
        check_scoped_snapshot_with_compiler(&snapshot, &cursors, program).is_ok()
    };
    assert!(accepts(&compiler("elsewhere", &elsewhere, 1)?));

    for (index, (report, status)) in [
        (elsewhere.clone(), 0),
        (elsewhere.clone(), 2),
        (elsewhere.clone(), 101),
        (elsewhere.clone(), 137),
        (String::new(), 0),
        (String::new(), 1),
        ("[]\n".to_owned(), 1),
        (format!("{elsewhere}thread 'main' panicked\n"), 1),
        // No usable location, or one outside every symbol.
        (error("\"file\":\"./app.sal\",\"startOffset\":null"), 1),
        (error("\"file\":\"\",\"startOffset\":0"), 1),
        (error("\"file\":\"./app.sal\",\"startOffset\":999999"), 1),
        // The error names a checked symbol, whatever its location says.
        (error("\"file\":\"./app.sal\",\"startOffset\":0,\"symbol\":\"cursors\""), 1),
    ]
    .into_iter()
    .enumerate()
    {
        let program = compiler(&format!("unusable-{index}"), &report, status)?;
        assert!(!accepts(&program), "exit {status} with {report}");
    }

    let (crashes, dir) = script("signal", "cat \"${0%/*}/report\" >&2\nkill -SEGV $$")?;
    std::fs::write(dir.join("report"), &elsewhere)?;
    assert!(!accepts(&crashes), "a crash is no verdict");
    Ok(())
}

#[test]
fn the_compiler_gets_a_private_folder_and_a_minimal_environment() -> TestResult {
    let (program, dir) = script(
        "environment",
        "here=\"${0%/*}\"\n/usr/bin/env > \"$here/env\"\npwd > \"$here/pwd\"\n\
         ls -ld .. > \"$here/mode\"\necho '[]'",
    )?;
    assert_eq!(check(&program)?, []);
    let seen = std::fs::read_to_string(dir.join("env"))?;
    let mut names: Vec<&str> = seen
        .lines()
        .filter_map(|line| line.split('=').next())
        .filter(|name| !["PWD", "SHLVL", "_", "OLDPWD"].contains(name))
        .collect();
    names.sort_unstable();
    assert_eq!(names, ["HOME", "PATH", "TMPDIR"], "{seen}");
    assert!(std::fs::read_to_string(dir.join("mode"))?.starts_with("drwx------"));
    let folder = std::fs::read_to_string(dir.join("pwd"))?;
    assert!(!Path::new(folder.trim()).exists(), "{folder} is removed");
    Ok(())
}

/// Stops the processes listed in `pids` of a stand-in compiler's folder, whatever the test found.
struct Leftovers(PathBuf);

impl Leftovers {
    /// The listed processes that still run `sleep` or the stand-in compiler.
    fn alive(&self) -> Vec<String> {
        let listed = std::fs::read_to_string(self.0.join("pids")).unwrap_or_default();
        let ours = |pid: &&str| {
            std::process::Command::new("ps")
                .args(["-o", "stat=,args=", "-p", pid])
                .output()
                .is_ok_and(|output| {
                    let line = String::from_utf8_lossy(&output.stdout).trim().to_owned();
                    let folder = self.0.to_string_lossy();
                    !line.starts_with('Z')
                        && (line.contains("sleep 30") || line.contains(folder.as_ref()))
                })
        };
        listed.lines().filter(ours).map(str::to_owned).collect()
    }
}

impl Drop for Leftovers {
    fn drop(&mut self) {
        for pid in self.alive() {
            let _ = std::process::Command::new("kill").args(["-9", &pid]).status();
        }
    }
}

/// The output and the lifetime of this compiler are bounded by itself: a checker that fails to
/// stop it must not fill a disk.
#[test]
fn a_compiler_that_prints_too_much_is_stopped_with_its_children() -> TestResult {
    let (program, dir) = script(
        "flood",
        "here=\"${0%/*}\"\necho $$ > \"$here/pids\"\nsleep 30 &\necho $! >> \"$here/pids\"\n\
         pwd > \"$here/pwd\"\nyes '[]' | head -c 8000000\nsleep 30",
    )?;
    let _ = std::fs::remove_file(dir.join("pids"));
    let leftovers = Leftovers(dir.clone());
    let started = std::time::Instant::now();
    assert_embedded_refusal(&program)?;
    assert!(started.elapsed() < std::time::Duration::from_secs(15), "stopped before the time limit");
    let pids = std::fs::read_to_string(dir.join("pids"))?;
    assert_eq!(pids.lines().count(), 2, "{pids}");
    for _ in 0..100 {
        if leftovers.alive().is_empty() {
            break;
        }
        std::thread::sleep(std::time::Duration::from_millis(20));
    }
    assert_eq!(leftovers.alive(), Vec::<String>::new(), "survivors");
    let folder = std::fs::read_to_string(dir.join("pwd"))?;
    assert!(!Path::new(folder.trim()).exists(), "{folder} is removed");
    Ok(())
}

/// The system stops a compiler that writes a large file anywhere, not only into its report.
#[test]
fn a_compiler_cannot_write_a_large_file() -> TestResult {
    let (program, dir) = script(
        "large-file",
        "head -c 8000000 /dev/zero > \"${0%/*}/large\"\necho '[]'",
    )?;
    let _ = check(&program)?;
    let size = std::fs::metadata(dir.join("large"))?.len();
    assert!(size <= 4 << 20, "{size} bytes");
    Ok(())
}

/// Only a repository with `checker = "project"` uses the compiler, and it cannot name one.
#[test]
fn a_repository_opts_in_to_its_compiler() {
    for known in [None, Some("embedded"), Some("project")] {
        let adapter = adapter_with_checker(known);
        assert!(adapter.is_some_and(|adapter| adapter.language() == "sal"), "{known:?}");
    }
    assert!(adapter_with_checker(Some("/bin/sh")).is_none());
}

/// Commit a changed `cursors`, which the embedded checker refuses, as a server does: through the
/// router, with the adapter for `checker`. Returns the refusal.
fn commit_as_a_server(checker: Option<&str>) -> Result<Option<String>, Box<dyn std::error::Error>> {
    let mut router = RouterAdapter::new();
    router.register("sal", adapter_with_checker(checker).ok_or("unknown checker")?);
    let snapshot = imported()?;
    let mut cursors = snapshot
        .live_symbols()
        .find(|(_, symbol)| symbol.display_name == "cursors")
        .map(|(_, symbol)| symbol.clone())
        .ok_or("cursors")?;
    cursors.body = cursors.body.replace("\"x\"", "\"z\"");
    cursors.rehash();
    let (mut store, _) = MemoryStore::init_with_root(snapshot, "main");
    let mut engine = CommitEngine::new(1);
    let tx = engine.begin_tx(&mut store, "agent", "main")?;
    engine.stage_write(&store, &router, tx, cursors, BTreeSet::new())?;
    Ok(engine.commit(&mut store, &router, tx).err().map(|error| format!("{error:?}")))
}

/// The part of the test below that needs `SAL_SACE_CHECKER`, which is read once per process.
#[test]
#[ignore = "started by a_server_commits_what_the_project_compiler_accepts"]
fn commits_with_the_configured_compiler() -> TestResult {
    for embedded in [None, Some("embedded")] {
        let refused = commit_as_a_server(embedded)?.ok_or("the embedded checker accepted")?;
        assert!(refused.contains("cannot assign to `cursor`"), "{refused}");
    }
    assert_eq!(commit_as_a_server(Some("project"))?, None);
    Ok(())
}

#[test]
fn a_server_commits_what_the_project_compiler_accepts() -> TestResult {
    let (program, dir) = script("server", "echo started >> \"${0%/*}/log\"\necho '[]'")?;
    let output = std::process::Command::new(std::env::current_exe()?)
        .args(["--exact", "commits_with_the_configured_compiler", "--ignored"])
        .env("SAL_SACE_CHECKER", &*program)
        .output()?;
    let report = String::from_utf8_lossy(&output.stdout);
    assert!(output.status.success() && report.contains("1 passed"), "{report}");
    assert!(dir.join("log").exists(), "the compiler never started");
    Ok(())
}
