//! The `namespace <path>` … `end` lines a stored symbol is wrapped in.
//!
//! A symbol's text names its namespaces itself, one wrapper line pair per nesting level, so it
//! reads and parses on its own. [`unwrap`] takes the pairs off again for the file projection,
//! which prints a pair once for all neighbours that share it. A pair with a comment on it, above
//! its header or below its `end` belongs to that symbol alone.

use sal_core::lexer::{TokenKind, tokenize_with_comments};
use sal_core::{Item, Module, parse_module};
use std::ops::Range;

/// One `namespace` … `end` line pair.
pub(crate) struct Level<'a> {
    pub path: Vec<String>,
    /// Where `before` starts in the stored text.
    pub start: usize,
    /// The lines above the header, down from the header of the level around it.
    pub before: &'a str,
    pub header: &'a str,
    pub footer: &'a str,
    /// The lines below the `end`, up to the `end` of the level around it.
    pub after: &'a str,
}

impl Level<'_> {
    /// Whether a comment stands at the header.
    pub(crate) fn opens_with_note(&self) -> bool {
        self.header.contains("--") || !self.before.trim().is_empty()
    }

    /// Whether a comment stands at the `end`.
    pub(crate) fn closes_with_note(&self) -> bool {
        self.footer.contains("--") || !self.after.trim().is_empty()
    }
}

/// A symbol's text without its wrapper lines.
pub(crate) struct Unwrapped<'a> {
    pub levels: Vec<Level<'a>>,
    pub inner: &'a str,
    /// Where `inner` starts in the stored text.
    pub inner_start: usize,
}

pub(crate) const fn is_line_break(c: char) -> bool {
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

/// Byte ranges of the lines of `text`, line ends included, split as the SAL lexer splits them.
// @sace-calls is_line_break
fn line_ranges(text: &str) -> Vec<Range<usize>> {
    let mut out = Vec::new();
    let mut start = 0;
    let mut chars = text.char_indices().peekable();
    while let Some((at, c)) = chars.next() {
        if !is_line_break(c) {
            continue;
        }
        let mut end = at + c.len_utf8();
        if c == '\r' && chars.next_if(|&(_, next)| next == '\n').is_some() {
            end += 1;
        }
        out.push(start..end);
        start = end;
    }
    if start < text.len() {
        out.push(start..text.len());
    }
    out
}

/// The path of a `namespace a::b` or `namespace a.b` line, with or without a comment behind it.
// @sace-calls tokenize_with_comments
pub(crate) fn header_path(line: &str) -> Option<Vec<String>> {
    if !line.trim_start().starts_with("namespace") {
        return None;
    }
    let (tokens, _) = tokenize_with_comments(line).ok()?;
    let mut kinds = tokens
        .iter()
        .map(|t| &t.kind)
        .filter(|k| !matches!(k, TokenKind::Newline | TokenKind::Eof));
    if !matches!(kinds.next()?, TokenKind::Ident(word) if word == "namespace") {
        return None;
    }
    let mut path = Vec::new();
    let mut sep: Option<&TokenKind> = None;
    loop {
        match kinds.next()? {
            TokenKind::Ident(segment) => path.push(segment.clone()),
            _ => return None,
        }
        match kinds.next() {
            None => return Some(path),
            Some(tok @ (TokenKind::Dot | TokenKind::ColonColon)) => {
                if let Some(prev) = sep && *prev != *tok {
                    return None;
                }
                sep = Some(tok);
            }
            Some(_) => return None,
        }
    }
}

/// Whether `line` is `end`, with or without a comment behind it.
pub(crate) fn is_footer(line: &str) -> bool {
    let rest = line.trim().strip_prefix("end").map(str::trim_start);
    rest.is_some_and(|rest| rest.is_empty() || rest.starts_with("--"))
}

/// Whether `inner` holds the items of `outer`, the whole text, without `path` around them.
fn same_items(outer: &Module, inner: &str, path: &[String]) -> bool {
    let Ok(inner) = parse_module(inner) else {
        return false;
    };
    !outer.items.is_empty()
        && outer.items.len() == inner.items.len()
        && outer.items.iter().zip(&inner.items).all(|(outer, inner)| {
            outer.kind_name() == inner.kind_name()
                && outer.name() == inner.name()
                && outer.visibility() == inner.visibility()
                && outer.namespace_path().strip_prefix(path) == Some(inner.namespace_path())
        })
}

/// What a line can be to [`empty_blocks`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Role {
    /// Blank or a comment.
    Nothing,
    Header,
    Footer,
    Code,
}

/// Which lines belong to a namespace block without any code in it.
pub(crate) fn empty_blocks(roles: impl Iterator<Item = Role>) -> Vec<bool> {
    let mut inside = Vec::new();
    // The headers with no code below them so far.
    let mut open = Vec::new();
    for (at, role) in roles.enumerate() {
        inside.push(false);
        match role {
            Role::Nothing => {}
            Role::Header => open.push(at),
            Role::Footer => {
                if let Some(block) = open.pop().and_then(|from| inside.get_mut(from..)) {
                    block.fill(true);
                }
            }
            Role::Code => open.clear(),
        }
    }
    inside
}

/// The lines that are code, without those of empty namespace blocks.
// @sace-calls header_path
// @sace-calls is_footer
// @sace-calls empty_blocks
fn code_lines<'a>(lines: impl Iterator<Item = &'a str>) -> Vec<bool> {
    let roles: Vec<Role> = lines
        .map(|line| match line.trim() {
            line if line.is_empty() || line.starts_with("--") => Role::Nothing,
            line if is_footer(line) => Role::Footer,
            line if header_path(line).is_some() => Role::Header,
            _ => Role::Code,
        })
        .collect();
    let inside = empty_blocks(roles.iter().copied());
    let is_code = |(role, inside): (&Role, bool)| *role != Role::Nothing && !inside;
    roles.iter().zip(inside).map(is_code).collect()
}

/// `body` without its wrapper lines. No levels for a symbol outside every namespace, and for a
/// text that is more than wrapped items (an agent may store any text that parses).
// @sace-calls line_ranges
// @sace-calls code_lines
// @sace-calls header_path
// @sace-calls is_footer
// @sace-calls same_items
pub(crate) fn unwrap(body: &str) -> Unwrapped<'_> {
    let bare = || Unwrapped {
        levels: Vec::new(),
        inner: body,
        inner_start: 0,
    };
    let lines = line_ranges(body);
    let line = |i: usize| body.get(lines[i].clone()).unwrap_or_default();
    let text = |from: usize, to: usize| match (lines.get(from), to.checked_sub(1)) {
        (Some(first), Some(last)) if from < to => {
            body.get(first.start..lines[last].end).unwrap_or_default()
        }
        _ => "",
    };
    let code = code_lines((0..lines.len()).map(line));
    let is_code = |i: &usize| code.get(*i).copied().unwrap_or_default();
    let start_of = |i: usize| lines.get(i).map_or(body.len(), |line| line.start);
    let mut found: Vec<(Level<'_>, &str, usize)> = Vec::new();
    let (mut top, mut bottom) = (0, lines.len());
    while let Some(header) = (top..bottom).find(is_code)
        && let Some(path) = header_path(line(header))
        && let Some(footer) = (header + 1..bottom).rev().find(is_code)
        && is_footer(line(footer))
    {
        let level = Level {
            path,
            start: start_of(top),
            before: text(top, header),
            header: line(header).trim_end_matches(is_line_break),
            footer: line(footer).trim_end_matches(is_line_break),
            after: text(footer + 1, bottom),
        };
        (top, bottom) = (header + 1, footer);
        found.push((level, text(top, bottom), start_of(top)));
    }
    if found.is_empty() {
        return bare();
    }
    let Ok(outer) = parse_module(body) else {
        return bare();
    };
    while let Some((_, inner, _)) = found.last() {
        let path: Vec<String> = found
            .iter()
            .flat_map(|(level, ..)| level.path.clone())
            .collect();
        if same_items(&outer, inner, &path) {
            break;
        }
        found.pop();
    }
    let Some(&(_, inner, inner_start)) = found.last() else {
        return bare();
    };
    Unwrapped {
        levels: found.into_iter().map(|(level, ..)| level).collect(),
        inner,
        inner_start,
    }
}

/// The indentation a namespace body has by default. It is left out of the stored text.
pub(crate) const INDENT: &str = "  ";

/// Whether the file shows the inner text behind [`INDENT`]: it is the body of a single bare
/// `namespace a.b` line and has a line without any indentation. In a file whose lines are stored as
/// written that says nothing.
pub(crate) fn is_shifted(symbol: &Unwrapped<'_>) -> bool {
    let [level] = symbol.levels.as_slice() else {
        return false;
    };
    !level.header.starts_with([' ', '\t'])
        && !level.opens_with_note()
        && !level.closes_with_note()
        && symbol
            .inner
            .split(is_line_break)
            .any(|line| !line.trim().is_empty() && !line.starts_with([' ', '\t']))
}

/// `inner` as the file shows it, ending with a line break. `shifted`: see [`is_shifted`].
// @sace-calls line_ranges
pub(crate) fn push_lines(out: &mut String, inner: &str, shifted: bool) {
    if shifted {
        for range in line_ranges(inner) {
            let line = inner.get(range).unwrap_or_default();
            if !line.trim().is_empty() {
                out.push_str(INDENT);
            }
            out.push_str(line);
        }
    } else {
        out.push_str(inner);
    }
    if !out.is_empty() && !out.ends_with('\n') {
        out.push('\n');
    }
}

/// `text` as its blank lines at the top, the lines between, and the blank lines at the bottom.
// @sace-calls line_ranges
pub(crate) fn split_blank_lines(text: &str) -> (&str, &str, &str) {
    let lines = line_ranges(text);
    let mut filled = lines.iter().filter(|line| {
        text.get((*line).clone())
            .is_some_and(|line| !line.trim().is_empty())
    });
    let Some(first) = filled.next() else {
        return (text, "", "");
    };
    let end = filled.next_back().unwrap_or(first).end;
    let (above, rest) = text.split_at(first.start);
    let (middle, below) = rest.split_at(end - first.start);
    (above, middle, below)
}

/// Whether `item`, the new text of the symbol called `name`, still names the namespace that is in.
///
/// # Errors
/// When some of its `namespace` lines are missing. Nothing else says where the symbol belongs, so
/// it would move out of its namespace. A text that names another one moves it on purpose.
pub(crate) fn check_namespace(name: &str, item: &Item) -> Result<(), String> {
    let new = item.qualified_name();
    let Some((stored, own)) = name.rsplit_once("::").filter(|_| new != name) else {
        return Ok(());
    };
    // The name of a test or law is any text.
    let is_text = matches!(item, Item::Test(_) | Item::Law(_));
    let path = item.namespace_path();
    let given = path.join("::");
    if matches!(item, Item::Use(_)) || is_text && item.name() != own {
        return Ok(());
    }
    let is_part = stored.len() > given.len()
        && (given.is_empty()
            || stored
                .strip_prefix(&given)
                .is_some_and(|rest| rest.starts_with("::"))
            || stored
                .strip_suffix(&given)
                .is_some_and(|rest| rest.ends_with("::")));
    if !is_part {
        return Ok(());
    }
    let path = stored.replace("::", ".");
    Err(format!(
        "the new text of `{name}` lacks `namespace` lines, so it would leave the namespace `{path}`; keep the `namespace` ... `end` lines that `read` shows around it, or write the whole file to move it"
    ))
}
