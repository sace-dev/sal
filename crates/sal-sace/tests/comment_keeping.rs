//! Writing a `.sal` file must keep its text and every `--` comment, wherever it stands, or fail.

use sace_engine::LanguageAdapter;
use sace_engine::slice::{native_projected_segments, splice_projection};
use sal_core::lexer::tokenize_with_comments;
use sal_sace::SalAdapter;
use std::path::Path;

const EVERYWHERE: &str = r#"-- file header, blank line below

-- separate block about the file

-- directly above one
function one(a: Int) returns Int -- after the signature
do
  -- first in body
  let b = a + 1 -- after a statement

  -- before return, after a blank
  if b > 2
    -- inside if
    return b
  else
    -- inside else
    return 0
  end
  -- last in body
end

-- between, blank below

namespace app.sub
  -- first in namespace, blank below

  -- above two
  public function two() returns Int
    return 2
  end
  -- last in namespace
end

record R
  -- above field
  x: Int -- after field
end -- after end

-- end of file
"#;

fn comments(src: &str) -> Vec<String> {
    let (_, found) = tokenize_with_comments(src).expect("tokenize");
    found.into_iter().map(|c| c.text.trim_end().to_owned()).collect()
}

/// What SACE would write back out for `src`.
fn stored(src: &str) -> Result<String, String> {
    let snap = SalAdapter::import_source("m.sal", src)?;
    let out = SalAdapter::new().project_container(&snap, &"ctr:m.sal".to_owned())?;
    Ok(out.files["m.sal"].clone())
}

#[test]
fn a_comment_in_any_place_survives() {
    let once = stored(EVERYWHERE).expect("import");
    assert_eq!(comments(&once), comments(EVERYWHERE), "{once}");
    let twice = stored(&once).expect("import again");
    assert_eq!(twice, once, "storing the stored text again changes nothing");
}

#[test]
fn comments_around_nested_namespaces_survive() {
    let src = "-- file\n\nnamespace a -- outer\n  namespace b\n    -- doc f\n    function f() returns Int\n      return 1 -- one\n    end\n    -- end of b\n  end -- closes b\n  -- before c\n  namespace c\n    function g() returns Int\n      return 2\n    end\n  end\nend\n-- end of file\n";
    let once = stored(src).expect("import");
    assert_eq!(comments(&once), comments(src), "{once}");
    let twice = stored(&once).expect("import again");
    assert_eq!(comments(&twice), comments(src), "{twice}");
}

#[test]
fn code_without_comments_is_still_printed_canonically() {
    let tidy = stored("function f( ) returns Int\n      return 1\nend\n").expect("import");
    assert!(tidy.contains("function f() returns Int") && tidy.contains("\n  return 1\n"), "{tidy}");
}

/// A reprint in another layout would make SACE refuse later edits: it splices an edited symbol into
/// the written bytes only where they match what it stored.
#[test]
fn a_wrapped_signature_is_kept_and_later_edits_splice_into_the_file() {
    let src = "namespace a.b\n  public function f(\n    x: Int,\n    y: Int\n  ) returns Int\n    effects none\n  do\n    return x + y\n  end\n\n  function g() returns Int\n    effects none\n  do\n    -- why\n    return 2\n  end\nend\n";
    let adapter = SalAdapter::new();
    let mut snap = SalAdapter::import_source("m.sal", src).expect("import");
    let container = "ctr:m.sal".to_owned();
    let before = adapter.project_container(&snap, &container).expect("project");
    assert_eq!(before.files["m.sal"], src);
    let g = snap.symbols.values_mut().find(|s| s.display_name == "a::b::g").expect("g");
    g.body = g.body.replace("return 2", "return 3");
    let after = adapter.project_container(&snap, &container).expect("project the edit");
    let segments = |p| native_projected_segments(p, "m.sal").expect("segments");
    let spliced = splice_projection(src, &segments(&before), &segments(&after));
    assert_eq!(spliced, Some(src.replace("return 2", "return 3")));
}

/// A file with nothing to hold its comments fails and names them, instead of storing nothing.
#[test]
fn a_comment_that_cannot_be_kept_fails_the_write() {
    let error = stored("\n-- only a note\n").expect_err("must not be dropped in silence");
    assert!(error.contains("m.sal:2") && error.contains("-- only a note"), "{error}");
}

/// Such a file does not stop the import of the repository it is in.
#[test]
fn a_file_of_comments_only_does_not_fail_an_import() {
    let files = [("a.sal", "function one() returns Int\n  return 1\nend\n"), ("notes.sal", "-- only a note\n")]
        .map(|(path, text)| (path.to_owned(), text.to_owned()));
    let snapshot = SalAdapter::import_map(&files.into()).expect("the repository imports");
    assert_eq!((snapshot.symbols.len(), snapshot.containers.len()), (1, 2));
}

/// Every `.sal` file of this repository keeps its comments.
#[test]
fn the_repositorys_own_files_keep_their_comments() {
    fn walk(dir: &Path, seen: &mut usize, bad: &mut Vec<String>) {
        for entry in std::fs::read_dir(dir).into_iter().flatten().flatten() {
            let path = entry.path();
            if path.is_dir() && !path.ends_with("target") {
                walk(&path, seen, bad);
            } else if path.extension().is_some_and(|e| e == "sal") {
                let Ok(src) = std::fs::read_to_string(&path) else { continue };
                if sal_core::parse_module(&src).is_err() {
                    continue;
                }
                *seen += 1;
                match stored(&src) {
                    Ok(out) if comments(&out) == comments(&src) => {}
                    Ok(_) => bad.push(format!("{}: comments differ", path.display())),
                    Err(e) => bad.push(format!("{}: {e}", path.display())),
                }
            }
        }
    }
    let (mut seen, mut bad) = (0, Vec::new());
    walk(&Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."), &mut seen, &mut bad);
    assert!(seen > 10, "found only {seen} files");
    assert!(bad.is_empty(), "{} of {seen}:\n{}", bad.len(), bad.join("\n"));
}
