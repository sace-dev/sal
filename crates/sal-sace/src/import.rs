//! Importing `.sal` sources/repositories into SACE snapshots.

use crate::comments::{body_with_comments, check_nothing_lost, item_comments};
use crate::layout::written_bodies;
use crate::record::FileLayout;
use crate::project::render_container_projection;
use crate::refs::returns_fn_value;
use crate::validate::{resolve_ref_edges, visibility_label};
use crate::{LANGUAGE, SalAdapter};
use sace_model::{Container, ContainerId, Contract, Snapshot, SymbolId, SymbolVersion};
use sal_core::lexer::{TokenKind, tokenize_with_comments};
use sal_core::{
    Item, Module, SymbolContract, extract_contract, extract_module_contracts, parse_item,
    parse_module, pretty_print_item, qualify,
};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

const SKIP_DIRS: &[&str] = &[".git", "target", "node_modules", "vendor", "dist", ".sace"];

/// Standalone `--` comment lines and split-line visibility prefixes indexed from `.sal` source.
pub(crate) struct SourceComments {
    comments_by_line: BTreeMap<u32, String>,
    visibility_line_before: BTreeMap<(u32, u32), u32>,
}

/// Indexes standalone `--` comment lines (excluding trailing inline comments on code lines) and
/// any `public`/`private` modifier placed on a preceding line.
// @sace-calls tokenize_with_comments
pub(crate) fn index_source_comments(src: &str) -> SourceComments {
    let Ok((tokens, comments)) = tokenize_with_comments(src) else {
        return SourceComments {
            comments_by_line: BTreeMap::new(),
            visibility_line_before: BTreeMap::new(),
        };
    };
    let mut code_lines = BTreeSet::new();
    let mut visibility_line_before = BTreeMap::new();
    let mut prev: Option<(u32, bool, &TokenKind)> = None;
    for tok in &tokens {
        if matches!(tok.kind, TokenKind::Newline | TokenKind::Eof) {
            continue;
        }
        let is_line_start = code_lines.insert(tok.span.line);
        if let Some((prev_line, prev_start, TokenKind::Ident(word))) = prev
            && prev_start
            && prev_line < tok.span.line
            && (word == "public" || word == "private")
        {
            visibility_line_before.insert((tok.span.line, tok.span.col), prev_line);
        }
        prev = Some((tok.span.line, is_line_start, &tok.kind));
    }
    let mut comments_by_line = BTreeMap::new();
    for comment in comments {
        if !code_lines.contains(&comment.span.line) {
            comments_by_line.insert(comment.span.line, comment.text);
        }
    }
    SourceComments {
        comments_by_line,
        visibility_line_before,
    }
}

/// Returns the contiguous leading `--` doc comment lines immediately above `item`, in source order.
pub(crate) fn leading_comments_for(comments: &SourceComments, item: &Item) -> Vec<String> {
    let span = item.span();
    let start_line = if matches!(item, Item::Use(_)) {
        span.line
    } else {
        comments
            .visibility_line_before
            .get(&(span.line, span.col))
            .copied()
            .unwrap_or(span.line)
    };
    let mut lines = Vec::new();
    let mut line = start_line.saturating_sub(1);
    while line >= 1 {
        let Some(text) = comments.comments_by_line.get(&line) else {
            break;
        };
        lines.push(text.clone());
        line -= 1;
    }
    lines.reverse();
    lines
}

/// The text to store for each item of `module`, as written in `src` where that is possible, and
/// what it does not say about the file.
// @sace-calls written_bodies
// @sace-calls item_comments
// @sace-calls body_with_comments
fn item_bodies(src: &str, module: &Module) -> (Vec<String>, FileLayout) {
    written_bodies(src, module).unwrap_or_else(|| {
        let own = item_comments(src, module);
        let print = |(item, own)| body_with_comments(item, &pretty_print_item(item), own);
        (module.items.iter().zip(&own).map(print).collect(), FileLayout::default())
    })
}

/// Import multiple `(rel_path -> source)` files into one linked SACE `Snapshot`.
pub fn load_map_snapshot(files: &BTreeMap<String, String>) -> Result<Snapshot, String> {
    load_map_snapshot_for(files, LANGUAGE)
}

// @sace-calls index_source_comments
// @sace-calls leading_comments_for
// @sace-calls item_bodies
// @sace-calls header
// @sace-calls check_nothing_lost
// @sace-calls render_container_projection
pub fn load_map_snapshot_for(
    files: &BTreeMap<String, String>,
    language: &str,
) -> Result<Snapshot, String> {
    let mut symbols: BTreeMap<SymbolId, SymbolVersion> = BTreeMap::new();
    let mut containers: BTreeMap<ContainerId, Container> = BTreeMap::new();
    let mut parsed_items: Vec<(SymbolId, ContainerId, Item)> = Vec::new();
    let mut container_uses: BTreeMap<ContainerId, Vec<sal_core::UseDecl>> = BTreeMap::new();
    let mut name_to_id: BTreeMap<String, SymbolId> = BTreeMap::new();
    // Choice variants resolve to their choice, so `ns::Red` / `case Red` pull it in.
    let mut variant_owners: Vec<(String, SymbolId)> = Vec::new();
    let mut modules: Vec<(&String, &String, Module)> = Vec::new();

    for (path_meta, src) in files {
        let module = parse_module(src).map_err(|e| format!("{path_meta}: {e}"))?;
        let source_comments = index_source_comments(src);
        let (bodies, layout) = item_bodies(src, &module);
        let container_id = format!("ctr:{path_meta}");
        let mut container = Container::new(&container_id, language, "module", path_meta, false);
        container.external_imports = layout.header()?;

        for (idx, (item, body)) in module.items.iter().cloned().zip(bodies).enumerate() {
            // Namespaced symbols are identified by their qualified `a::b::name`.
            // `use` declarations are file-local, so their symbol id is scoped by container path.
            let qualified = item.qualified_name();
            let sym_id = match &item {
                Item::Use(_) => format!("{language}:use:{path_meta}:{qualified}"),
                _ => format!("{language}:{}:{qualified}", item.namespace()),
            };
            if let Some(existing) = symbols.get(&sym_id) {
                return Err(format!(
                    "{path_meta}:{}: duplicate {} `{}` (`{sym_id}` already defined in `{}`)",
                    item.span().line,
                    item.kind_name(),
                    qualified,
                    existing.container_id,
                ));
            }
            match &item {
                Item::Use(u) => {
                    container_uses.entry(container_id.clone()).or_default().push(u.clone());
                }
                _ => {
                    name_to_id.insert(qualified.clone(), sym_id.clone());
                }
            }
            if let Item::Choice(choice) = &item {
                variant_owners.extend(choice.variants.iter().map(|v| (qualify(&choice.namespace, &v.name), sym_id.clone())));
            } else if let Item::Flags(flags) = &item {
                variant_owners.extend(flags.members.iter().map(|m| {
                    (qualify(&flags.namespace, &format!("{}::{}", flags.name, m.name)), sym_id.clone())
                }));
            }
            container.members.push(sym_id.clone());

            let sc = extract_contract(&item);
            let doc = leading_comments_for(&source_comments, &item).join("\n");
            let mut sv = SymbolVersion {
                symbol_id: sym_id.clone(),
                alive: true,
                language: language.to_string(),
                kind: item.kind_name().to_string(),
                display_name: qualified.clone(),
                namespace: item.namespace().to_string(),
                container_id: container_id.clone(),
                parent_id: None,
                // @sace-calls visibility_label
                visibility: visibility_label(&item).to_string(),
                body,
                doc,
                contract: Contract::new(language, sc.surface),
                refs: BTreeSet::new(),
                order_rank: idx as u64,
                body_hash: String::new(),
                version_hash: String::new(),
                body_commit: String::new(),
                meta_commit: String::new(),
                last_commit: String::new(),
                sym_ver: 0,
                source_line: Some(item.span().line),
            };
            sv.rehash();
            symbols.insert(sym_id.clone(), sv);
            parsed_items.push((sym_id, container_id.clone(), item));
        }

        container.rehash();
        containers.insert(container_id, container);
        modules.push((path_meta, src, module));
    }

    for (variant, owner) in variant_owners {
        name_to_id.entry(variant).or_insert(owner);
    }
    // @sace-calls returns_fn_value
    let fn_returning: BTreeSet<SymbolId> =
        parsed_items.iter().filter(|(_, _, item)| returns_fn_value(item)).map(|(id, _, _)| id.clone()).collect();
    for (sym_id, container_id, item) in &parsed_items {
        if let Some(sv) = symbols.get_mut(sym_id) {
            let uses = container_uses.get(container_id).map_or(&[][..], Vec::as_slice);
            sv.refs = resolve_ref_edges(item, uses, &name_to_id, &|id| fn_returning.contains(id));
            sv.rehash();
        }
    }

    let snapshot = Snapshot::from_maps(symbols, containers);
    // A file of comments only has no symbol to hold them; importing a repository skips its check.
    for (path_meta, src, module) in modules.into_iter().filter(|(_, _, module)| !module.items.is_empty()) {
        let projected = render_container_projection(&snapshot, &format!("ctr:{path_meta}"))?;
        let text = projected.files.get(path_meta).map_or("", String::as_str);
        check_nothing_lost(path_meta, src, &module, text)?;
    }
    Ok(snapshot)
}

/// Import a single `.sal` source string into a SACE `Snapshot` (zero disk I/O).
pub fn load_source_snapshot(path_meta: &str, src: &str) -> Result<Snapshot, String> {
    load_source_snapshot_for(path_meta, src, LANGUAGE)
}

/// Import a single source string under `language` into a SACE `Snapshot` (zero disk I/O).
pub fn load_source_snapshot_for(
    path_meta: &str,
    src: &str,
    language: &str,
) -> Result<Snapshot, String> {
    let mut files = BTreeMap::new();
    files.insert(path_meta.to_string(), src.to_string());
    let snapshot = load_map_snapshot_for(&files, language)?;
    if snapshot.symbols.is_empty() {
        // Writing one file of comments only would store nothing.
        check_nothing_lost(path_meta, src, &Module { items: Vec::new() }, "")?;
    }
    Ok(snapshot)
}

/// Contracts for every live SAL symbol, with facts derived over the whole snapshot.
pub fn load_symbol_contracts(
    snapshot: &Snapshot,
) -> Result<BTreeMap<SymbolId, SymbolContract>, String> {
    let mut ids = Vec::new();
    let mut items = Vec::new();
    for (id, sv) in snapshot.live_symbols() {
        if sv.language == LANGUAGE {
            items.push(parse_item(&sv.body).map_err(|e| format!("{id}: {e}"))?);
            ids.push(id.clone());
        }
    }
    let contracts = extract_module_contracts(&Module { items });
    Ok(ids.into_iter().zip(contracts).collect())
}

/// A `.sal` file's text through the one shared reader ([`sal_core::lexer::read_regular_source`]:
/// regular files of at most 16 MiB, never a link, FIFO or device); this crate supplies only the
/// two file-system calls, since `sal-core` does no file I/O.
// @sace-calls read_regular_source
fn read_sal_file(path: &Path) -> Result<String, String> {
    let meta = fs::symlink_metadata(path).map_err(|e| format!("read `{}`: {e}", path.display()))?;
    sal_core::lexer::read_regular_source(meta.is_file(), meta.len(), || {
        let file = fs::File::open(path)?;
        let is_file = file.metadata().is_ok_and(|opened| opened.is_file());
        Ok((file, is_file))
    })
    .map_err(|e| format!("read `{}`: {e}", path.display()))
}

/// Walks `dir` without following links (a linked directory could loop or leave the repository);
/// every `.sal` entry goes through the shared bounded, regular-file-only reader, so a linked,
/// special or oversized `.sal` entry is an error, never followed, blocked on or read unbounded.
// @sace-calls read_sal_file
fn collect_source_files(
    root: &Path,
    dir: &Path,
    out: &mut BTreeMap<String, String>,
    matches_path: fn(&str) -> bool,
) -> Result<(), String> {
    let entries = fs::read_dir(dir).map_err(|e| format!("read_dir `{}`: {e}", dir.display()))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("dir entry: {e}"))?;
        let path = entry.path();
        let kind = entry.file_type().map_err(|e| format!("dir entry `{}`: {e}", path.display()))?;
        if kind.is_dir() {
            if let Some(name) = path.file_name().and_then(|n| n.to_str())
                && SKIP_DIRS.contains(&name)
            {
                continue;
            }
            collect_source_files(root, &path, out, matches_path)?;
        } else if let Ok(rel) = path.strip_prefix(root) {
            let rel_str = rel.to_string_lossy().replace('\\', "/");
            if matches_path(&rel_str) {
                let text = read_sal_file(&path)?;
                out.insert(rel_str, text);
            }
        }
    }
    Ok(())
}

pub fn load_repo_snapshot(repo_root: &str) -> Result<Snapshot, String> {
    load_repo_snapshot_for(repo_root, LANGUAGE, SalAdapter::is_sal_path)
}

pub fn load_repo_snapshot_for(
    repo_root: &str,
    language: &str,
    matches_path: fn(&str) -> bool,
) -> Result<Snapshot, String> {
    let root = Path::new(repo_root);
    let mut files = BTreeMap::new();
    collect_source_files(root, root, &mut files, matches_path)?;
    load_map_snapshot_for(&files, language)
}

// @sace-calls read_sal_file
pub fn load_files_snapshot(repo_root: &str, rel_paths: &[String]) -> Result<Snapshot, String> {
    load_files_snapshot_for(repo_root, rel_paths, LANGUAGE, SalAdapter::is_sal_path)
}

// @sace-calls read_sal_file
pub fn load_files_snapshot_for(
    repo_root: &str,
    rel_paths: &[String],
    language: &str,
    matches_path: fn(&str) -> bool,
) -> Result<Snapshot, String> {
    let root = Path::new(repo_root);
    let mut files = BTreeMap::new();
    for rel in rel_paths {
        if !matches_path(rel) {
            continue;
        }
        let full = root.join(rel);
        let text = read_sal_file(&full)?;
        files.insert(rel.replace('\\', "/"), text);
    }
    load_map_snapshot_for(&files, language)
}

#[cfg(test)]
mod tests {
    use super::{load_files_snapshot, load_repo_snapshot, load_source_snapshot};
    use crate::project::render_container_projection;
    use std::fs;
    use std::path::{Path, PathBuf};

    const ONE: &str = "function one() returns Int\n  return 1\nend\n";

    struct Scratch(PathBuf);

    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn scratch(tag: &str) -> Result<Scratch, String> {
        let dir = std::env::temp_dir().join(format!("sal_sace_import_{tag}_{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(dir.join("sub")).map_err(|e| e.to_string())?;
        Ok(Scratch(dir))
    }

    /// `load_repo_snapshot` and `load_files_snapshot(["x.sal"])` must both refuse `x.sal`.
    fn refused(root: &Path, root_str: &str, name: &str, want: &str) -> Result<(), String> {
        let repo = load_repo_snapshot(root_str).err().ok_or(format!("{name}: repo import accepted it"))?;
        let files = load_files_snapshot(root_str, &[name.to_owned()]).err().ok_or(format!("{name}: file import accepted it"))?;
        assert!(repo.contains(want) && files.contains(want), "{name}: want `{want}` in `{repo}` / `{files}`");
        fs::remove_file(root.join(name)).map_err(|e| e.to_string())
    }

    #[test]
    fn imports_refuse_links_special_and_oversized_files() -> Result<(), String> {
        let dir = scratch("special")?;
        let root = &dir.0;
        let root_str = root.to_str().ok_or("non-UTF-8 temp dir")?;
        fs::write(root.join("sub/a.sal"), format!("\u{FEFF}{ONE}")).map_err(|e| e.to_string())?;
        // A linked directory is never walked (it used to be, importing `one` twice).
        #[cfg(unix)]
        std::os::unix::fs::symlink(root.join("sub"), root.join("alias")).map_err(|e| e.to_string())?;
        let snap = load_repo_snapshot(root_str)?;
        assert!(snap.containers.contains_key("ctr:sub/a.sal") && snap.containers.len() == 1, "{:?}", snap.containers.keys());
        #[cfg(unix)]
        {
            std::os::unix::fs::symlink(root.join("sub/a.sal"), root.join("link.sal")).map_err(|e| e.to_string())?;
            refused(root, root_str, "link.sal", "expected a regular .sal file")?;
            let fifo = root.join("pipe.sal");
            if std::process::Command::new("mkfifo").arg(&fifo).status().is_ok_and(|s| s.success()) {
                refused(root, root_str, "pipe.sal", "expected a regular .sal file")?;
            }
        }
        let big = usize::try_from(sal_core::lexer::MAX_SOURCE_BYTES).map_err(|e| e.to_string())? + 1;
        fs::write(root.join("big.sal"), "\n".repeat(big)).map_err(|e| e.to_string())?;
        refused(root, root_str, "big.sal", "larger than")
    }

    #[test]
    fn projection_line_offsets_count_lone_carriage_returns() -> Result<(), String> {
        let two = "function a() returns Int\n  return 1\nend\n\nfunction b() returns Int\n  return 2\nend\n";
        let mut snap = load_source_snapshot("m.sal", two)?;
        let a = snap.symbols.get_mut("sal:value:a").ok_or("symbol `a`")?;
        "function a() returns Int\r  return 1\rend".clone_into(&mut a.body);
        let projected = render_container_projection(&snap, &"ctr:m.sal".to_owned())?;
        let offsets: Vec<u32> = projected.maps.get("m.sal").ok_or("map")?.iter().map(|e| e.line_offset).collect();
        assert_eq!(offsets, [0, 4], "`b` starts after `a`'s three lexer lines and the blank separator");
        Ok(())
    }
}
