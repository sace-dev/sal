//! Keeping the comments of a `.sal` file when it is imported as symbols.
//!
//! SACE stores a file as its symbols, so a comment survives only inside a symbol body. A file is
//! normally stored as written (see [`crate::layout`]). One that cannot be taken apart by whole
//! lines is stored here as canonical prints, except where a symbol has comments inside, or only
//! its signature is laid out differently. Comments between symbols go to the next one (or to the
//! last one, at the end of a namespace or file). [`check_nothing_lost`] then refuses an import
//! whose projection would lose a comment or change the program.

use sal_core::lexer::{Comment, Token, TokenKind, split_lines, strip_bom, tokenize_with_comments};
use sal_core::{Item, Module, parse_module};
use std::collections::BTreeMap;
use std::fmt::Write as _;

/// The text of one item and the comments around it.
#[derive(Default)]
pub(crate) struct ItemComments {
    /// Lines above the item, its doc block included; blank lines are kept as empty strings.
    pub leading: Vec<String>,
    /// The item as written, with a comment behind its `end`. `None` when its place is unclear.
    pub code: Option<Vec<String>>,
    /// Whether comments sit inside `code` or behind its `end`.
    pub commented: bool,
    /// Lines below the item.
    pub trailing: Vec<String>,
}

/// One item's tokens (`start..=end`) and the last token that only closes namespaces after it.
pub(crate) struct Extent {
    pub start: usize,
    pub end: usize,
    closed: usize,
}

pub(crate) struct Source<'a> {
    pub lines: Vec<&'a str>,
    pub tokens: Vec<Token>,
    comments: Vec<Comment>,
}

const fn at(token: &Token) -> (u32, u32) {
    (token.span.line, token.span.col)
}

fn index(n: u32) -> usize {
    usize::try_from(n).unwrap_or(usize::MAX).saturating_sub(1)
}

fn is_word(token: &Token, words: &[&str]) -> bool {
    matches!(&token.kind, TokenKind::Ident(word) if words.contains(&word.as_str()))
}

impl<'a> Source<'a> {
    /// `None` when `src` has no tokens the lexer accepts.
    pub(crate) fn read(src: &'a str) -> Option<Self> {
        let src = strip_bom(src);
        let (mut tokens, comments) = tokenize_with_comments(src).ok()?;
        tokens.retain(|t| !matches!(t.kind, TokenKind::Newline | TokenKind::Eof));
        Some(Self { lines: split_lines(src), tokens, comments })
    }

    /// First token of every item of `module`, in order.
    // @sace-calls start_of
    fn starts(&self, module: &Module) -> Option<Vec<usize>> {
        let mut starts = Vec::with_capacity(module.items.len());
        for item in &module.items {
            let floor = starts.last().map_or(0, |&s: &usize| s + 1);
            starts.push(self.start_of(item, floor)?);
        }
        Some(starts)
    }

    /// The tokens of every item of `module`.
    // @sace-calls starts
    // @sace-calls extent
    pub(crate) fn extents(&self, module: &Module) -> Option<Vec<Option<Extent>>> {
        let starts = self.starts(module)?;
        let limit = |i: usize| starts.get(i + 1).copied().unwrap_or(self.tokens.len());
        Some(starts.iter().enumerate().map(|(i, &s)| self.extent(s, limit(i))).collect())
    }

    /// First token of `item`: its span's token, or what precedes it on that line, or a
    /// `public`/`private` on a line of its own above.
    // @sace-calls is_word
    fn start_of(&self, item: &Item, floor: usize) -> Option<usize> {
        let span = item.span();
        let mut start = self.tokens.iter().position(|t| at(t) == (span.line, span.col))?;
        while start > floor && self.tokens[start - 1].span.line == span.line {
            start -= 1;
        }
        if start > floor && is_word(&self.tokens[start - 1], &["public", "private"]) {
            start -= 1;
        }
        Some(start)
    }

    /// Written lines of tokens `start..=end`, without the indentation of the first one.
    // @sace-calls index
    fn text(&self, start: usize, end: usize) -> Option<Vec<String>> {
        let first = self.tokens.get(start)?.span;
        let last = self.tokens.get(end)?.span.line;
        let indent = index(first.col);
        let lines = self.lines.get(index(first.line)..=index(last))?;
        let dedent = |line: &&str| {
            let pad = line.chars().take(indent).take_while(|c| matches!(c, ' ' | '\t')).count();
            line.chars().skip(pad).collect::<String>().trim_end().to_owned()
        };
        Some(lines.iter().map(dedent).collect())
    }

    /// Where the item starting at `start` ends: the longest run before `limit` that is one item,
    /// once the `namespace` headers and the `end`s that follow it are taken off.
    // @sace-calls is_word
    fn extent(&self, start: usize, limit: usize) -> Option<Extent> {
        let mut stop = limit;
        let mut closed = None;
        while stop > start {
            let one = self.text(start, stop - 1).and_then(|lines| parse_module(&lines.join("\n")).ok());
            if one.is_some_and(|m| m.items.len() == 1) {
                let end = stop - 1;
                return Some(Extent { start, end, closed: closed.unwrap_or(end) });
            }
            if self.tokens[stop - 1].kind == TokenKind::End {
                closed.get_or_insert(stop - 1);
                stop -= 1;
            } else {
                stop = (start..stop).rev().find(|&t| is_word(&self.tokens[t], &["namespace"]))?;
            }
        }
        None
    }

    /// `comments` as own lines, one blank line kept wherever something else stood between them.
    /// `below` is the source line that follows them, or 0.
    fn own_lines(&self, comments: &[&Comment], above: u32, below: u32) -> Vec<String> {
        let mut out: Vec<String> = Vec::new();
        let mut previous = above;
        for comment in comments {
            if previous != 0 && previous + 1 != comment.span.line {
                out.push(String::new());
            }
            out.push(comment.text.trim_end().to_owned());
            let beside_code = self.tokens.iter().any(|t| t.span.line == comment.span.line);
            previous = if beside_code { u32::MAX - 1 } else { comment.span.line };
        }
        if below != 0 && !out.is_empty() && previous + 1 != below {
            out.push(String::new());
        }
        out
    }
}

/// The text and comments each item of `module` (parsed from `src`) has to carry. An item whose
/// place in the text is unclear is reprinted; [`check_nothing_lost`] then reports what that costs.
// @sace-calls at
// @sace-calls read
// @sace-calls starts
// @sace-calls extents
// @sace-calls text
// @sace-calls own_lines
pub(crate) fn item_comments(src: &str, module: &Module) -> Vec<ItemComments> {
    let nothing = || module.items.iter().map(|_| ItemComments::default()).collect();
    let Some(source) = Source::read(src) else { return nothing() };
    let Some(starts) = source.starts(module) else { return nothing() };
    let Some(extents) = source.extents(module) else { return nothing() };
    let mut out = Vec::with_capacity(extents.len());
    let mut from = 0;
    for (i, extent) in extents.iter().enumerate() {
        let Some(extent) = extent else {
            out.push(ItemComments::default());
            from = starts.get(i + 1).map_or(from, |&next| {
                source.comments.partition_point(|c| (c.span.line, c.span.col) < at(&source.tokens[next]))
            });
            continue;
        };
        let start = at(&source.tokens[extent.start]);
        let end_line = source.tokens[extent.end].span.line;
        let closed_line = source.tokens[extent.closed].span.line;
        let upto = |line: u32| source.comments.partition_point(|c| c.span.line <= line);
        let above = source.comments.partition_point(|c| (c.span.line, c.span.col) < start).max(from);
        let inside = upto(end_line).max(above);
        let owned = if i + 1 == extents.len() { source.comments.len() } else { upto(closed_line) };
        let owned = if extent.closed == extent.end && i + 1 < extents.len() { inside } else { owned.max(inside) };
        let picked = |a: usize, b: usize| source.comments[a..b].iter().collect::<Vec<_>>();
        out.push(ItemComments {
            leading: source.own_lines(&picked(from, above), 0, start.0),
            code: source.text(extent.start, extent.end),
            commented: inside > above,
            trailing: source.own_lines(&picked(inside, owned), end_line, 0),
        });
        from = owned;
    }
    out
}

/// Whether two layouts of one function agree from the `do` line on.
fn same_below_signature(written: &[&str], printed: &[&str]) -> bool {
    let start = |lines: &[&str]| lines.iter().position(|line| *line == "do");
    start(written).zip(start(printed)).is_some_and(|(a, b)| written[a..] == printed[b..])
}

/// `rendered` (the canonical print of `item`) with the written text and comments of `own` in place.
// @sace-calls same_below_signature
pub(crate) fn body_with_comments(item: &Item, rendered: &str, own: &ItemComments) -> String {
    let lines: Vec<&str> = rendered.trim_end_matches('\n').split('\n').collect();
    let (header, code, footer) = match lines.as_slice() {
        [header, code @ .., footer] if !item.namespace_path().is_empty() => (Some(*header), code.to_vec(), Some(*footer)),
        _ => (None, lines, None),
    };
    let written = own.code.iter().map(|lines| lines.iter().map(String::as_str).collect::<Vec<_>>());
    let code = written.into_iter().find(|written| own.commented || same_below_signature(written, &code)).unwrap_or(code);
    let above = own.leading.iter().map(String::as_str);
    let below = own.trailing.iter().map(String::as_str);
    let mut body = header.into_iter().chain(above).chain(code).chain(below).chain(footer).collect::<Vec<_>>().join("\n");
    if rendered.ends_with('\n') {
        body.push('\n');
    }
    body
}

/// Every comment in `src` with its line, trailing spaces dropped.
fn comments_of(src: &str) -> Vec<(u32, String)> {
    tokenize_with_comments(strip_bom(src))
        .map(|(_, comments)| comments.into_iter().map(|c| (c.span.line, c.text.trim_end().to_owned())).collect())
        .unwrap_or_default()
}

/// Refuses an import that would not give the file back: `projected` is what SACE would write out
/// for `src`, and it must hold the same program and every comment.
// @sace-calls comments_of
pub(crate) fn check_nothing_lost(path: &str, src: &str, module: &Module, projected: &str) -> Result<(), String> {
    let mut kept: BTreeMap<String, usize> = BTreeMap::new();
    for (_, text) in comments_of(projected) {
        *kept.entry(text).or_default() += 1;
    }
    let mut lost = Vec::new();
    for (line, text) in comments_of(src) {
        match kept.get_mut(&text) {
            Some(left) if *left > 0 => *left -= 1,
            _ => lost.push((line, text)),
        }
    }
    if let Some((line, _)) = lost.first() {
        let mut message = format!("{path}:{line}: storing this file would drop {} comment(s), so nothing was written:", lost.len());
        for (line, text) in &lost {
            let _ = write!(message, "\n  line {line}: {text}");
        }
        message.push_str("\nPut each of them directly above, inside or below a declaration.");
        return Err(message);
    }
    let same = parse_module(projected).is_ok_and(|again| module.eq_ignoring_spans(&again));
    if same { Ok(()) } else { Err(format!("{path}:1: storing this file would change its code, so nothing was written")) }
}
