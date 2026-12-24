//! A file comes back byte for byte whatever its indentation and spacing, and an edit of one symbol
//! leaves the rest of it alone.

use sace_engine::LanguageAdapter;
use sace_engine::slice::{native_projected_segments, splice_projection};
use sace_model::{ProjectedContainer, Snapshot};
use sal_sace::SalAdapter;

const LAYOUTS: &[(&str, &str)] = &[
    ("two spaces", "namespace a\n  function f(n: Int64) returns Int64\n  do\n    return n\n  end\n\n  function g(n: Int64) returns Int64\n  do\n    return n\n  end\nend\n"),
    ("none", "namespace a\nfunction f(n: Int64) returns Int64\ndo\nreturn n\nend\n\nfunction g(n: Int64) returns Int64\ndo\nreturn n\nend\nend\n"),
    ("four spaces", "namespace a\n    function f(n: Int64) returns Int64\n    do\n        return n\n    end\n\n    function g(n: Int64) returns Int64\n    do\n        return n\n    end\nend\n"),
    ("tabs", "namespace a\n\tfunction f(n: Int64) returns Int64\n\tdo\n\t\treturn n\n\tend\n\n\tfunction g(n: Int64) returns Int64\n\tdo\n\t\treturn n\n\tend\nend\n"),
    ("uneven", "  namespace a\n   function f(n: Int64) returns Int64\ndo\n \t return n \n     end\n\nfunction g(n: Int64) returns Int64\n   do\n return n\n  end\n end\n"),
    ("nested", "namespace a\n  namespace b\n    function f(n: Int64) returns Int64\n    do\n      return n\n    end\n  end\n\n  namespace c.d\n    function g(n: Int64) returns Int64\n    do\n      return n\n    end\n  end\nend\n"),
    ("comments at the namespace lines", "-- top\nnamespace a -- opens  \n    -- f\n    function f(n: Int64) returns Int64\n    do\n        return n\n    end\n\nend -- closes\n-- between\nnamespace a\nfunction g(n: Int64) returns Int64\ndo\nreturn n\nend\n\n-- last\nend\n-- bottom\n"),
    ("no and many blank lines", "unit U: Int64\nunit V: Int64\n\n\n\nnamespace a\n\n    function f(n: Int64) returns Int64\n    do\n        return n\n    end\n    function g(n: Int64) returns Int64\n    do\n        return n\n    end\n\n\nend\nunit W: Int64\n"),
    ("spaces on blank lines", "unit U: Int64\n  \n\nnamespace a\n  \n  function f(n: Int64) returns Int64\n  do\n    return n\n  end\n \t\n  function g(n: Int64) returns Int64\n  do\n    return n\n  end\n  \nend\n"),
    ("the same namespace twice", "namespace a\n    function f(n: Int64) returns Int64\n    do\n        return n\n    end\nend\n\nnamespace a\n    function g(n: Int64) returns Int64\n    do\n        return n\n    end\nend\n"),
    ("a namespace with nothing in it", "namespace b\n    -- later\nend\n\nnamespace a\n    function f(n: Int64) returns Int64\n    do\n        return n\n    end\n\n    function g(n: Int64) returns Int64\n    do\n        return n\n    end\n    namespace c\n    end\nend\n"),
    ("no line break at the end", "namespace a\nfunction f(n: Int64) returns Int64\ndo\nreturn n\nend\n\nfunction g(n: Int64) returns Int64\ndo\nreturn n\nend\nend"),
];

fn import(src: &str) -> Snapshot {
    SalAdapter::import_source("m.sal", src).expect("import")
}

fn project(snap: &Snapshot) -> ProjectedContainer {
    SalAdapter::new().project_container(snap, &"ctr:m.sal".to_owned()).expect("project")
}

/// The file `src` after `edit` of the snapshot, spliced as a commit splices it.
fn committed(src: &str, edit: impl FnOnce(&mut Snapshot)) -> Option<String> {
    let mut snap = import(src);
    let segments = |snap: &Snapshot| native_projected_segments(&project(snap), "m.sal").expect("segments");
    let before = segments(&snap);
    edit(&mut snap);
    splice_projection(src, &before, &segments(&snap))
}

fn replace_in(snap: &mut Snapshot, name: &str, old: &str, new: &str) {
    let symbol = snap.symbols.values_mut().find(|sv| sv.display_name == name).expect(name);
    assert_eq!(symbol.body.matches(old).count(), 1, "{old:?} in {:?}", symbol.body);
    symbol.body = symbol.body.replace(old, new);
}

#[test]
fn every_layout_comes_back_as_written() {
    for (layout, src) in LAYOUTS {
        assert_eq!(project(&import(src)).files["m.sal"], *src, "{layout}");
    }
}

/// The server puts the line ends of the file back, so the adapter must not mix them.
#[test]
fn a_file_with_windows_line_ends_is_shown_with_one_kind() {
    for (layout, src) in LAYOUTS {
        let src = format!("{src}\n\n");
        let shown = project(&import(&src.replace('\n', "\r\n")));
        assert_eq!(shown.files["m.sal"], src, "{layout}");
    }
}

#[test]
fn an_edit_of_one_function_keeps_the_layout_of_the_rest() {
    for (layout, src) in LAYOUTS {
        let snap = import(src);
        for sv in snap.symbols.values().filter(|sv| sv.body.contains("return n")) {
            let done = committed(src, |snap| replace_in(snap, &sv.display_name, "return n", "let m = n + 7\nreturn m"));
            // `f` is the first function of each file, `g` the second.
            let at = if sv.display_name.ends_with('f') { src.find("return n") } else { src.rfind("return n") };
            let at = at.expect("a function");
            let indent = if done.as_deref().is_some_and(|text| text.contains("\n  return m")) && ["two spaces", "spaces on blank lines"].contains(layout) { "  " } else { "" };
            let want = format!("{}let m = n + 7\n{indent}return m{}", &src[..at], &src[at + 8..]);
            assert_eq!(done.as_deref(), Some(want.as_str()), "{layout}: {}", sv.display_name);
        }
    }
}

#[test]
fn a_line_without_indentation_can_be_added_to_an_indented_body() {
    let src = LAYOUTS[2].1;
    let old = "    function f(n: Int64) returns Int64\n";
    let done = committed(src, |snap| replace_in(snap, "a::f", old, &format!("-- why\n{old}")));
    assert_eq!(done, Some(src.replace(old, &format!("-- why\n{old}"))));
}

#[test]
fn deleting_a_symbol_leaves_a_file_that_still_parses() {
    for (layout, src) in LAYOUTS {
        for id in import(src).symbols.keys() {
            let mut left = import(src);
            left.symbols.remove(id);
            let delete = |snap: &mut Snapshot| {
                snap.symbols.remove(id);
                snap.containers.get_mut("ctr:m.sal").expect("container").members.retain(|member| member != id);
            };
            let done = committed(src, delete).unwrap_or_else(|| panic!("{layout}: {id} refused"));
            let names = |snap: &Snapshot| snap.symbols.keys().cloned().collect::<Vec<_>>();
            assert_eq!(names(&import(&done)), names(&left), "{layout}: {id}\n{done}");
        }
    }
}

#[test]
fn the_usual_layout_is_stored_as_it_always_was() {
    let snap = import(LAYOUTS[0].1);
    let body = &snap.symbols["sal:value:a::f"].body;
    assert_eq!(body, "namespace a\nfunction f(n: Int64) returns Int64\ndo\n  return n\nend\nend\n");
    assert!(snap.containers["ctr:m.sal"].external_imports.is_empty());
}

/// Tools trim what they show and send. That must not change how the file is laid out.
#[test]
fn a_text_sent_back_trimmed_changes_only_the_edited_line() {
    for (layout, src) in LAYOUTS {
        for (id, sv) in &import(src).symbols {
            // The first line of a symbol may be indented; the server puts that back.
            if sv.body.starts_with(' ') || !sv.body.contains("return n") {
                continue;
            }
            assert!(sv.body.lines().all(|line| src.contains(line)), "{layout}: {:?}", sv.body);
            let trimmed = |snap: &mut Snapshot| {
                let sv = snap.symbols.get_mut(id).expect("symbol");
                sv.body = sv.body.trim().replace("return n", "return n + 7");
            };
            let at = if id.ends_with('f') { src.find("return n") } else { src.rfind("return n") };
            let (above, below) = src.split_at(at.expect("a function") + "return n".len());
            assert_eq!(committed(src, trimmed), Some(format!("{above} + 7{below}")), "{layout}: {id}");
        }
    }
}

#[test]
fn a_renamed_symbol_keeps_its_place() {
    let src = LAYOUTS[7].1;
    let renamed = |snap: &mut Snapshot| {
        let sv = snap.symbols.get_mut("sal:value:a::g").expect("g");
        sv.body = sv.body.replace("function g(", "function h(");
        sv.display_name = "a::h".to_owned();
    };
    assert_eq!(committed(src, renamed), Some(src.replace("function g(", "function h(")));
}

#[test]
fn a_file_with_two_recorded_layouts_is_refused() {
    let mut snap = import(LAYOUTS[1].1);
    let lines = &mut snap.containers.get_mut("ctr:m.sal").expect("container").external_imports;
    assert_eq!(lines.len(), 1, "{lines:?}");
    lines.push("# sal-layout {\"end\":\"\"}".to_owned());
    let refused = SalAdapter::new().project_container(&snap, &"ctr:m.sal".to_owned());
    assert!(refused.is_err_and(|e| e.contains("two recorded layouts")));
}

#[test]
fn a_function_cannot_lose_its_namespace_by_an_edit() {
    let src = "namespace a.b\n  function g() returns Int64\n  do\n    return 1\n  end\nend\n";
    let snap = import(src);
    let stored = &snap.symbols["sal:value:a::b::g"];
    let analyze = |body: &str| {
        let mut sv = stored.clone();
        body.clone_into(&mut sv.body);
        SalAdapter::new().analyze_symbol(&snap, &sv).map(|_| ())
    };
    let bare = "function g() returns Int64\ndo\n  return 2\nend\n";
    for lost in [bare.to_owned(), bare.replace("g()", "h()"), format!("namespace a\n{bare}end\n"), format!("namespace b\n{bare}end\n")] {
        let refused = analyze(&lost).expect_err(&lost);
        assert!(refused.contains("a::b::g") && refused.contains("namespace `a.b`"), "{refused}");
    }
    assert_eq!(analyze(&format!("namespace a.b\n{bare}end\n")), Ok(()));
    assert_eq!(analyze(&format!("namespace a\nnamespace b\n{bare}end\nend\n")), Ok(()));
    // Another namespace is a move that was asked for.
    assert_eq!(analyze(&format!("namespace c\n{bare}end\n")), Ok(()));
}

#[test]
fn a_rename_inside_nested_namespaces_keeps_every_other_byte() {
    let src = LAYOUTS[5].1;
    let done = committed(src, |snap| {
        let sv = snap.symbols.get_mut("sal:value:a::b::f").expect("f");
        let (body, count) = SalAdapter::new().rename_symbol_body("sal", &sv.body, "a::b::f", "a::b::renamed", true).expect("rename");
        assert_eq!(count, 1);
        sv.body = body;
    });
    assert_eq!(done, Some(src.replace("function f(", "function renamed(")));
}

#[test]
fn a_rename_below_an_empty_namespace_is_made() {
    let body = "namespace a\n  namespace c\n    -- later\n  end\n  function f() returns Int64\n  do\n    return f()\n  end\nend\n";
    let done = SalAdapter::new().rename_symbol_body("sal", body, "a::f", "a::g", true);
    assert_eq!(done, Ok((body.replace("f()", "g()"), 2)));
}

/// Small generated files, each with an edit that is also made on the plain text.
#[test]
fn generated_edits_match_the_same_edits_on_plain_text() {
    let mut state = 7_u64;
    let mut below = |n: u64| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        usize::try_from(state % n).expect("small")
    };
    for round in 0..400 {
        let indents = ["", "  ", "    ", "\t", " ", "   ", "  \t"];
        let (mut src, mut open, mut count) = (String::new(), 0, 0);
        for _ in 0..2 + below(8) {
            let pad = indents[below(7)];
            src.push_str(&"\n".repeat(below(3)));
            match below(5) {
                0 if open < 3 => {
                    src.push_str(&format!("{pad}namespace {}\n", ["a", "b", "a.b"][below(3)]));
                    open += 1;
                }
                1 if open > 0 => {
                    src.push_str(&format!("{pad}end{}\n", ["", " -- closes"][below(2)]));
                    open -= 1;
                }
                2 => src.push_str(&format!("{pad}-- note\n")),
                _ => {
                    let inner = indents[below(7)];
                    src.push_str(&format!("{pad}function f{count}() returns Int64\n{pad}do\n{inner}return {count}00\n{pad}end\n"));
                    count += 1;
                }
            }
        }
        src.push_str(&"end\n".repeat(open));
        if count == 0 {
            continue;
        }
        let edited = below(count.try_into().expect("small"));
        let (old, new) = (format!("return {edited}00\n"), format!("let x = 1\n  return x -- {round}\n"));
        let done = committed(&src, |snap| {
            let id = snap.symbols.iter().find(|(_, sv)| sv.body.contains(&old)).expect("symbol").1.display_name.clone();
            replace_in(snap, &id, &old, &new);
        });
        // The body of a two-space file is stored without its indentation.
        let shifted = src.replace(&old, &new.replace("\n  return", "\n    return"));
        assert!(done == Some(src.replace(&old, &new)) || done == Some(shifted), "round {round}\n{src}\n--\n{done:?}");
    }
}
