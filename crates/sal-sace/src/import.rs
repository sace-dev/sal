//! Importing `.sal` sources/repositories into SACE snapshots and projecting containers back to text.

use crate::refs::returns_fn_value;
use crate::validate::{resolve_ref_edges, visibility_label};
use crate::{LANGUAGE, SalAdapter};
use sace_model::{
    Container, ContainerId, Contract, ProjectedContainer, Snapshot, SymbolId, SymbolMapEntry,
    SymbolVersion,
};
use sal_core::{
    Item, Module, SymbolContract, extract_contract, extract_module_contracts, parse_item,
    parse_module, pretty_print_item, qualify,
};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

const SKIP_DIRS: &[&str] = &[".git", "target", "node_modules", "vendor", "dist", ".sace"];

/// Import multiple `(rel_path -> source)` `.sal` files into one linked SACE `Snapshot`.
pub fn load_map_snapshot(files: &BTreeMap<String, String>) -> Result<Snapshot, String> {
    let mut symbols: BTreeMap<SymbolId, SymbolVersion> = BTreeMap::new();
    let mut containers: BTreeMap<ContainerId, Container> = BTreeMap::new();
    let mut parsed_items: Vec<(SymbolId, Item)> = Vec::new();
    let mut name_to_id: BTreeMap<String, SymbolId> = BTreeMap::new();
    // Choice variants resolve to their choice, so `ns::Red` / `case Red` pull it in.
    let mut variant_owners: Vec<(String, SymbolId)> = Vec::new();

    for (path_meta, src) in files {
        let module = parse_module(src).map_err(|e| format!("{path_meta}: {e}"))?;
        let container_id = format!("ctr:{path_meta}");
        let mut container = Container::new(&container_id, LANGUAGE, "module", path_meta, false);

        for (idx, item) in module.items.into_iter().enumerate() {
            // Namespaced symbols are identified by their qualified `a::b::name`.
            let qualified = item.qualified_name();
            let sym_id = format!("sal:{}:{qualified}", item.namespace());
            if let Some(existing) = symbols.get(&sym_id) {
                return Err(format!(
                    "{path_meta}:{}: duplicate {} `{}` (`{sym_id}` already defined in `{}`)",
                    item.span().line,
                    item.kind_name(),
                    qualified,
                    existing.container_id,
                ));
            }
            name_to_id.insert(qualified.clone(), sym_id.clone());
            if let Item::Choice(choice) = &item {
                variant_owners.extend(choice.variants.iter().map(|v| (qualify(&choice.namespace, &v.name), sym_id.clone())));
            }
            container.members.push(sym_id.clone());

            let sc = extract_contract(&item);
            let body = pretty_print_item(&item);
            let mut sv = SymbolVersion {
                symbol_id: sym_id.clone(),
                alive: true,
                language: LANGUAGE.to_string(),
                kind: item.kind_name().to_string(),
                display_name: qualified.clone(),
                namespace: item.namespace().to_string(),
                container_id: container_id.clone(),
                parent_id: None,
                // @sace-calls visibility_label
                visibility: visibility_label(&item).to_string(),
                body,
                doc: String::new(),
                contract: Contract::new(LANGUAGE, sc.surface),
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
            parsed_items.push((sym_id, item));
        }

        container.rehash();
        containers.insert(container_id, container);
    }

    for (variant, owner) in variant_owners {
        name_to_id.entry(variant).or_insert(owner);
    }
    // @sace-calls returns_fn_value
    let fn_returning: BTreeSet<SymbolId> =
        parsed_items.iter().filter(|(_, item)| returns_fn_value(item)).map(|(id, _)| id.clone()).collect();
    for (sym_id, item) in &parsed_items {
        if let Some(sv) = symbols.get_mut(sym_id) {
            sv.refs = resolve_ref_edges(item, &name_to_id, &|id| fn_returning.contains(id));
            sv.rehash();
        }
    }

    Ok(Snapshot::from_maps(symbols, containers))
}

/// Import a single `.sal` source string into a SACE `Snapshot` (zero disk I/O).
pub fn load_source_snapshot(path_meta: &str, src: &str) -> Result<Snapshot, String> {
    let mut files = BTreeMap::new();
    files.insert(path_meta.to_string(), src.to_string());
    load_map_snapshot(&files)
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
fn collect_sal_files(
    root: &Path,
    dir: &Path,
    out: &mut BTreeMap<String, String>,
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
            collect_sal_files(root, &path, out)?;
        } else if let Ok(rel) = path.strip_prefix(root) {
            let rel_str = rel.to_string_lossy().replace('\\', "/");
            if SalAdapter::is_sal_path(&rel_str) {
                let text = read_sal_file(&path)?;
                out.insert(rel_str, text);
            }
        }
    }
    Ok(())
}

pub fn load_repo_snapshot(repo_root: &str) -> Result<Snapshot, String> {
    let root = Path::new(repo_root);
    let mut files = BTreeMap::new();
    collect_sal_files(root, root, &mut files)?;
    load_map_snapshot(&files)
}

// @sace-calls read_sal_file
pub fn load_files_snapshot(repo_root: &str, rel_paths: &[String]) -> Result<Snapshot, String> {
    let root = Path::new(repo_root);
    let mut files = BTreeMap::new();
    for rel in rel_paths {
        if !SalAdapter::is_sal_path(rel) {
            continue;
        }
        let full = root.join(rel);
        let text = read_sal_file(&full)?;
        files.insert(rel.replace('\\', "/"), text);
    }
    load_map_snapshot(&files)
}

// @sace-calls count_lines
pub fn render_container_projection(
    snapshot: &Snapshot,
    container_id: &ContainerId,
) -> Result<ProjectedContainer, String> {
    let ctr = snapshot
        .containers
        .get(container_id)
        .ok_or_else(|| format!("unknown container `{container_id}`"))?;
    let mut text = String::new();
    let mut entries = Vec::new();
    let mut line_offset: u32 = 0;

    for sym_id in &ctr.members {
        let Some(sv) = snapshot.symbols.get(sym_id) else {
            continue;
        };
        if !sv.alive {
            continue;
        }
        if !text.is_empty() {
            text.push('\n');
            line_offset = line_offset.saturating_add(1);
        }
        let start_byte = text.len();
        text.push_str(&sv.body);
        if !text.ends_with('\n') {
            text.push('\n');
        }
        let end_byte = text.len();
        // Lines counted exactly as the lexer counts them (`str::lines` misses a lone `\r`).
        let sym_lines = sal_core::lexer::count_lines(text.get(start_byte..).unwrap_or_default());
        let sym_lines = u32::try_from(sym_lines).map_err(|_| "too many lines".to_owned())?;
        entries.push(SymbolMapEntry {
            start_byte,
            end_byte,
            symbol_id: Some(sym_id.clone()),
            line_offset,
        });
        line_offset = line_offset.saturating_add(sym_lines);
    }

    let mut files = BTreeMap::new();
    files.insert(ctr.path_meta.clone(), text);
    let mut maps = BTreeMap::new();
    maps.insert(ctr.path_meta.clone(), entries);
    Ok(ProjectedContainer { files, maps })
}

#[cfg(test)]
mod tests {
    use super::{load_files_snapshot, load_repo_snapshot, load_source_snapshot, render_container_projection};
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
        let two = "function a() returns Int\n  return 1\nend\nfunction b() returns Int\n  return 2\nend\n";
        let mut snap = load_source_snapshot("m.sal", two)?;
        let a = snap.symbols.get_mut("sal:value:a").ok_or("symbol `a`")?;
        "function a() returns Int\r  return 1\rend".clone_into(&mut a.body);
        let projected = render_container_projection(&snap, &"ctr:m.sal".to_owned())?;
        let offsets: Vec<u32> = projected.maps.get("m.sal").ok_or("map")?.iter().map(|e| e.line_offset).collect();
        assert_eq!(offsets, [0, 4], "`b` starts after `a`'s three lexer lines and the blank separator");
        Ok(())
    }
}
