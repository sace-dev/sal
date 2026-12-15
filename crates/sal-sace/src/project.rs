//! Projecting SACE containers back to `.sal` source text, coalescing consecutive symbols that share
//! an identical outer `namespace <path> ... end` wrapper into a single block.

use sace_model::{ContainerId, ProjectedContainer, Snapshot, SymbolMapEntry};
use sal_core::lexer::{TokenKind, count_lines, split_lines, tokenize_with_comments};
use sal_core::parse_module;
use std::collections::BTreeMap;

const fn is_line_break(c: char) -> bool {
    matches!(
        c,
        '\n' | '\r'
            | '\u{0b}'
            | '\u{0c}'
            | '\u{1c}'
            | '\u{1d}'
            | '\u{1e}'
            | '\u{85}'
            | '\u{2028}'
            | '\u{2029}'
    )
}

// @sace-calls is_line_break
fn split_namespace_wrapper(body: &str) -> Option<(&str, &str)> {
    let mut chars = body.char_indices().peekable();
    let (header_end, after_header_start) = loop {
        let (at, c) = chars.next()?;
        if is_line_break(c) {
            if c == '\r' {
                chars.next_if(|&(_, next)| next == '\n');
            }
            let next = chars.peek().map_or(body.len(), |&(i, _)| i);
            break (at, next);
        }
    };
    let header_line = body.get(..header_end)?;
    let rest = body.get(after_header_start..)?;
    let trimmed = rest.trim_end_matches(|c: char| c == ' ' || c == '\t' || is_line_break(c));
    let last_line_start = trimmed
        .char_indices()
        .rev()
        .find(|&(_, c)| is_line_break(c))
        .map_or(0, |(at, c)| at + c.len_utf8());
    let closing_line = trimmed.get(last_line_start..)?;
    if closing_line.trim_matches([' ', '\t']) != "end" {
        return None;
    }
    let inner = rest.get(..last_line_start)?;
    Some((header_line, inner))
}

// @sace-calls tokenize_with_comments
fn parse_namespace_header(line: &str) -> Option<Vec<String>> {
    if !line.trim_start_matches([' ', '\t']).starts_with("namespace") {
        return None;
    }
    let (tokens, comments) = tokenize_with_comments(line).ok()?;
    if !comments.is_empty() {
        return None;
    }
    let meaningful: Vec<&TokenKind> = tokens
        .iter()
        .map(|t| &t.kind)
        .filter(|k| !matches!(k, TokenKind::Eof))
        .collect();
    if meaningful.len() < 2 || !meaningful.len().is_multiple_of(2) {
        return None;
    }
    match meaningful.first()? {
        TokenKind::Ident(word) if word == "namespace" => {}
        _ => return None,
    }
    let mut segments = Vec::with_capacity(meaningful.len() / 2);
    for (idx, kind) in meaningful.iter().skip(1).enumerate() {
        if idx.is_multiple_of(2) {
            match kind {
                TokenKind::Ident(seg) => segments.push(seg.clone()),
                _ => return None,
            }
        } else if !matches!(kind, TokenKind::Dot) {
            return None;
        }
    }
    Some(segments)
}

/// If `body` opens with `namespace <path>` and closes with its matching outer `end`, returns the
/// canonical dotted `<path>` and the inner text between them. Verified via [`parse_module`] so an
/// inner `end`, multiple top-level blocks, or comments outside the wrapper are never stripped.
// @sace-calls split_namespace_wrapper
// @sace-calls parse_namespace_header
// @sace-calls parse_module
fn unwrap_outer_namespace(body: &str) -> Option<(String, &str)> {
    let (header_line, inner) = split_namespace_wrapper(body)?;
    let segments = parse_namespace_header(header_line)?;
    let outer_mod = parse_module(body).ok()?;
    if outer_mod.items.is_empty() {
        return None;
    }
    let inner_mod = parse_module(inner).ok()?;
    if inner_mod.items.len() != outer_mod.items.len() {
        return None;
    }
    for (outer_item, inner_item) in outer_mod.items.iter().zip(&inner_mod.items) {
        let outer_ns = outer_item.namespace_path();
        let inner_ns = inner_item.namespace_path();
        if outer_item.kind_name() != inner_item.kind_name()
            || outer_item.name() != inner_item.name()
            || outer_item.visibility() != inner_item.visibility()
            || outer_ns.len() != segments.len() + inner_ns.len()
            || outer_ns.get(..segments.len()) != Some(segments.as_slice())
            || outer_ns.get(segments.len()..) != Some(inner_ns)
        {
            return None;
        }
    }
    Some((segments.join("."), inner))
}

// @sace-calls split_lines
// @sace-calls is_line_break
fn push_inner_body(out: &mut String, inner: &str) {
    let already_indented = split_lines(inner)
        .into_iter()
        .filter(|line| !line.trim().is_empty())
        .all(|line| line.starts_with(' ') || line.starts_with('\t'));
    if already_indented {
        out.push_str(inner);
        return;
    }
    let mut pos = 0;
    let mut chars = inner.char_indices().peekable();
    while let Some((at, c)) = chars.next() {
        if !is_line_break(c) {
            continue;
        }
        let line = inner.get(pos..at).unwrap_or_default();
        if c == '\r' {
            chars.next_if(|&(_, next)| next == '\n');
        }
        let next_pos = chars.peek().map_or(inner.len(), |&(next, _)| next);
        let brk = inner.get(at..next_pos).unwrap_or_default();
        if !line.trim().is_empty() {
            out.push_str("  ");
        }
        out.push_str(line);
        out.push_str(brk);
        pos = next_pos;
    }
    if pos < inner.len() {
        let line = inner.get(pos..).unwrap_or_default();
        if !line.trim().is_empty() {
            out.push_str("  ");
        }
        out.push_str(line);
    }
}

/// Project one container to `.sal` text and exact per-symbol byte/line map entries.
/// Consecutive live symbols sharing the exact same outer `namespace <path> ... end` wrapper are
/// coalesced into a single `namespace <path> ... end` block.
// @sace-calls count_lines
// @sace-calls unwrap_outer_namespace
// @sace-calls push_inner_body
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
    let mut open_ns: Option<String> = None;
    let mut prev_top_use = false;

    for sym_id in &ctr.members {
        let Some(sv) = snapshot.symbols.get(sym_id) else {
            continue;
        };
        if !sv.alive {
            continue;
        }
        let unwrapped = unwrap_outer_namespace(&sv.body);
        let same_ns = matches!(
            (&open_ns, &unwrapped),
            (Some(cur), Some((next, _))) if cur == next
        );
        if !same_ns && open_ns.take().is_some() {
            text.push_str("end\n");
            line_offset = line_offset.saturating_add(1);
        }
        let is_top_use = sv.kind == "use" && unwrapped.is_none();
        if !(text.is_empty() || (prev_top_use && is_top_use)) {
            text.push('\n');
            line_offset = line_offset.saturating_add(1);
        }
        prev_top_use = is_top_use;
        if !same_ns
            && let Some((ns, _)) = &unwrapped
        {
            text.push_str("namespace ");
            text.push_str(ns);
            text.push('\n');
            line_offset = line_offset.saturating_add(1);
            open_ns = Some(ns.clone());
        }
        let start_byte = text.len();
        if let Some((_, inner)) = unwrapped {
            push_inner_body(&mut text, inner);
        } else {
            text.push_str(&sv.body);
        }
        if !text.ends_with('\n') {
            text.push('\n');
        }
        let end_byte = text.len();
        // Lines counted exactly as the lexer counts them (`str::lines` misses a lone `\r`).
        let sym_lines = count_lines(text.get(start_byte..).unwrap_or_default());
        let sym_lines = u32::try_from(sym_lines).map_err(|_| "too many lines".to_owned())?;
        entries.push(SymbolMapEntry {
            start_byte,
            end_byte,
            symbol_id: Some(sym_id.clone()),
            line_offset,
        });
        line_offset = line_offset.saturating_add(sym_lines);
    }

    if open_ns.is_some() {
        text.push_str("end\n");
    }

    let mut files = BTreeMap::new();
    files.insert(ctr.path_meta.clone(), text);
    let mut maps = BTreeMap::new();
    maps.insert(ctr.path_meta.clone(), entries);
    Ok(ProjectedContainer { files, maps })
}
