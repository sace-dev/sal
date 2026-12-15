//! `--` comment preservation for `sal fmt`. The lexer reports every comment it skips
//! ([`tokenize_with_comments`]); each one is anchored to the source token it follows (a trailing
//! comment) or precedes (a full-line comment). The source and the canonical output tokens are
//! aligned, and each comment is re-inserted next to its anchor's output line: trailing comments at
//! the end of that line, full-line comments on their own lines just before it, indented like it.
//!
//! Placement is purely a function of the formatted code and the comments' order, so a second run
//! puts every comment back where it already is. Comment order is kept by construction: a comment
//! whose anchor would land before an earlier comment moves after it (as a full-line comment).
//! Blank lines directly before or after a full-line comment are kept (never doubled).

use sal_core::lexer::{Token, TokenKind, tokenize, tokenize_with_comments};

/// A comment's slot in the output: `2 * line` (own line(s) before 0-based output `line`) or
/// `2 * line + 1` (trailing at the end of `line`). Slots are ordered like the output text.
struct Placed {
    slot: usize,
    text: String,
    blank_before: bool,
    blank_after: bool,
}

/// Tokens that carry program text (layout `Newline`s and the final `Eof` are not anchors).
fn significant(tokens: Vec<Token>) -> Vec<Token> {
    tokens.into_iter().filter(|t| !matches!(t.kind, TokenKind::Newline | TokenKind::Eof)).collect()
}

/// Every comment's text (trailing whitespace dropped, as the formatter drops it), in source order.
pub(super) fn comment_texts(src: &str) -> Result<Vec<String>, String> {
    let (_, comments) = tokenize_with_comments(src).map_err(|e| e.to_string())?;
    Ok(comments.into_iter().map(|c| c.text.trim_end().to_owned()).collect())
}

/// Whether two equal-length runs of `src[a..]` and `out[b..]` match for `RUN` tokens (or to both ends).
fn runs_match(src: &[Token], out: &[Token], a: usize, b: usize) -> bool {
    const RUN: usize = 3;
    let len = RUN.min(src.len() - a).min(out.len() - b);
    (len == RUN || (a + len == src.len() && b + len == out.len())) && (0..len).all(|k| src[a + k].kind == out[b + k].kind)
}

/// For each source token, the index of the equal output token it aligns with. Equal tokens pair up
/// greedily; at a difference (an added `effects none` / `do`, `var` printed as `let mut`, dropped
/// grouping) the nearest point where a few tokens agree again resynchronises both streams.
// @sace-calls runs_match
fn align(src: &[Token], out: &[Token]) -> Vec<Option<usize>> {
    const WINDOW: usize = 64;
    let mut partner = vec![None; src.len()];
    let (mut i, mut j) = (0, 0);
    while i < src.len() && j < out.len() {
        if src[i].kind == out[j].kind {
            partner[i] = Some(j);
            (i, j) = (i + 1, j + 1);
            continue;
        }
        let resync = (1..=WINDOW).find_map(|d| {
            (0..=d).map(|di| (i + di, j + d - di)).find(|&(a, b)| a < src.len() && b < out.len() && runs_match(src, out, a, b))
        });
        let Some((a, b)) = resync else { break };
        (i, j) = (a, b);
    }
    partner
}

/// 0-based index of a 1-based lexer line.
fn line_index(line: u32) -> usize {
    usize::try_from(line).map_or(0, |l| l.saturating_sub(1))
}

/// Leading spaces of a formatted line; a comment just before an `end` indents like the block body.
fn indent_for(line: &str) -> usize {
    let pad = line.len() - line.trim_start().len();
    let first = line.trim_start().split(|c: char| !c.is_ascii_alphanumeric() && c != '_').next().unwrap_or_default();
    if first == "end" { pad + 2 } else { pad }
}

/// Re-inserts the comments of `src` into `formatted` (the canonical code of the same module).
// @sace-calls significant
// @sace-calls split_lines
// @sace-calls align
// @sace-calls place
// @sace-calls emit
// @sace-calls line_index
pub(super) fn reinsert(src: &str, formatted: &str) -> Result<String, String> {
    let (src_tokens, comments) = tokenize_with_comments(src).map_err(|e| e.to_string())?;
    if comments.is_empty() {
        return Ok(formatted.to_owned());
    }
    let src_tokens = significant(src_tokens);
    let out_tokens = significant(tokenize(formatted).map_err(|e| format!("internal formatter error: {e}"))?);
    let partner = align(&src_tokens, &out_tokens);
    let src_lines = sal_core::lexer::split_lines(src);
    let mut out_lines: Vec<&str> = formatted.split('\n').collect();
    if out_lines.last() == Some(&"") {
        out_lines.pop();
    }
    let out_line = |k: usize| line_index(out_tokens[k].span.line);
    let blank = |line: u32| line >= 1 && src_lines.get(line_index(line)).is_some_and(|l| l.trim().is_empty());
    let mut placed: Vec<Placed> = Vec::with_capacity(comments.len());
    for comment in comments {
        let at = (comment.span.line, comment.span.col);
        let prev = src_tokens.partition_point(|t| (t.span.line, t.span.col) < at).checked_sub(1);
        let trailing = prev.is_some_and(|p| src_tokens[p].span.line == comment.span.line);
        let (slot, blank_before, blank_after) = if let (true, Some(p)) = (trailing, prev) {
            let anchor = (0..=p).rev().find_map(|k| partner[k]);
            (anchor.map_or(0, |k| 2 * out_line(k) + 1), false, false)
        } else {
            let next = prev.map_or(0, |p| p + 1);
            let anchor = (next..src_tokens.len()).find_map(|k| partner[k]);
            let slot = anchor.map_or(2 * out_lines.len(), |k| 2 * out_line(k));
            (slot, blank(comment.span.line - 1), blank(comment.span.line + 1))
        };
        let text = comment.text.trim_end().to_owned();
        placed.push(place(placed.last(), &out_lines, Placed { slot, text, blank_before, blank_after }));
    }
    Ok(emit(&out_lines, &placed))
}

/// Keeps comment order: a comment wanting a slot before (or the same trailing slot as) the previous
/// comment joins the previous own-line group, or starts one before the next non-blank line.
fn place(last: Option<&Placed>, out_lines: &[&str], mut want: Placed) -> Placed {
    let Some(last) = last else { return want };
    if want.slot > last.slot || (want.slot == last.slot && last.slot % 2 == 0) {
        return want;
    }
    want.slot = if last.slot % 2 == 0 {
        last.slot
    } else {
        let next = (last.slot / 2 + 1..out_lines.len()).find(|&l| !out_lines[l].trim().is_empty()).unwrap_or(out_lines.len());
        2 * next
    };
    (want.blank_before, want.blank_after) = (false, false);
    want
}

/// Output text plus the blank-line state the comment placement needs.
struct Writer {
    out: String,
    /// The last written line was blank (true at the top: no blank line is ever added there).
    last_blank: bool,
    /// A full-line comment asked for a blank line after it.
    pending_blank: bool,
}

impl Writer {
    fn line(&mut self, line: &str) {
        let is_blank = line.trim().is_empty();
        if self.pending_blank && !is_blank && !self.last_blank {
            self.out.push('\n');
        }
        self.out.push_str(line);
        self.out.push('\n');
        (self.pending_blank, self.last_blank) = (false, is_blank);
    }

    fn own_line_comment(&mut self, pad: usize, comment: &Placed) {
        if comment.blank_before && !self.last_blank {
            self.out.push('\n');
            self.last_blank = true;
        }
        self.line(&format!("{}{}", " ".repeat(pad), comment.text));
        self.pending_blank = comment.blank_after;
    }
}

/// Writes the formatted lines with every placed comment (slots ascending, as `place` keeps them).
// @sace-calls indent_for
// @sace-calls own_line_comment
// @sace-calls line
fn emit(out_lines: &[&str], placed: &[Placed]) -> String {
    let mut w = Writer { out: String::new(), last_blank: true, pending_blank: false };
    let mut next = placed.iter().peekable();
    for l in 0..=out_lines.len() {
        let pad = out_lines.get(l).map_or(0, |line| indent_for(line));
        while let Some(c) = next.next_if(|c| c.slot == 2 * l) {
            w.own_line_comment(pad, c);
        }
        let Some(line) = out_lines.get(l) else { break };
        if line.is_empty()
            && next.peek().is_some_and(|c| c.slot == 2 * (l + 1) && !c.blank_before)
        {
            continue;
        }
        match next.next_if(|c| c.slot == 2 * l + 1) {
            Some(c) => w.line(&format!("{line} {}", c.text)),
            None => w.line(line),
        }
    }
    w.out
}
