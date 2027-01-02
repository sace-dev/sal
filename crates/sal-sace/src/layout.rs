//! Taking a `.sal` file apart into symbols without changing how it is written.
//!
//! SAL does not care about indentation, so a file may have any. Each symbol keeps its lines as
//! they are, inside the `namespace` … `end` lines around it (see [`crate::wrapper`]), and SACE
//! can put an edited symbol back between the untouched bytes of its file.

use crate::comments::{Extent, Source};
use crate::record::{FileLayout, Spot, key};
use crate::wrapper::{INDENT, Role, empty_blocks, header_path, is_footer, is_shifted, unwrap};
use sal_core::{Item, Module, parse_module};
use std::collections::BTreeMap;
use std::ops::Range;

/// A `namespace` block of the file: its header and `end` lines without comments.
struct Block {
    path: Vec<String>,
    header: String,
    footer: String,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Line {
    Blank,
    Note,
    Header { noted: bool },
    Footer { noted: bool },
    Code,
}

/// The lines of a file, and what each of them is.
struct Lines<'a> {
    text: &'a [&'a str],
    kinds: Vec<Line>,
}

fn line_kind(line: &str) -> Line {
    let text = line.trim();
    let noted = text.contains("--");
    if text.is_empty() {
        Line::Blank
    } else if text.starts_with("--") {
        Line::Note
    } else if is_footer(text) {
        Line::Footer { noted }
    } else if header_path(text).is_some() {
        Line::Header { noted }
    } else {
        Line::Code
    }
}

fn indent_of(line: &str) -> &str {
    line.get(..line.len() - line.trim_start().len())
        .unwrap_or_default()
}

impl<'a> Lines<'a> {
    /// Makes the blocks that open and close within `gap`, the lines between two items, notes: they
    /// belong to an item next to them, as a comment does.
    // @sace-calls empty_blocks
    fn note_empty_blocks(&mut self, gap: Range<usize>) {
        let Some(kinds) = self.kinds.get_mut(gap) else {
            return;
        };
        let of_block = empty_blocks(kinds.iter().map(|kind| match kind {
            Line::Blank | Line::Note => Role::Nothing,
            Line::Header { .. } => Role::Header,
            Line::Footer { .. } => Role::Footer,
            Line::Code => Role::Code,
        }));
        for (kind, _) in kinds.iter_mut().zip(of_block).filter(|(_, inside)| *inside) {
            *kind = Line::Note;
        }
    }

    /// The lines `at` without the blank ones at the start.
    fn skip_blank_lines(&self, at: impl Iterator<Item = usize>) -> Vec<&'a str> {
        at.filter_map(|at| self.text.get(at).zip(self.kinds.get(at)))
            .skip_while(|(_, kind)| matches!(kind, Line::Blank))
            .map(|(line, _)| *line)
            .collect()
    }

    /// The blank lines `head` starts with, and the lines below them.
    fn blank_lines_above(&self, head: Range<usize>) -> (String, Range<usize>) {
        let is_blank = |at: &usize| self.kinds.get(*at) == Some(&Line::Blank);
        let filled = head.start + head.clone().take_while(is_blank).count();
        let blank = self.text.get(head.start..filled).unwrap_or_default();
        let gap = blank.iter().flat_map(|line| [*line, "\n"]).collect();
        (gap, filled..head.end)
    }

    /// The blocks opened and closed in `range`, from the outside in. `stack` holds those still
    /// open.
    // @sace-calls indent_of
    fn follow_blocks(
        &self,
        range: Range<usize>,
        stack: &mut Vec<usize>,
        blocks: &mut Vec<Block>,
    ) -> Option<()> {
        for (line, kind) in self
            .text
            .get(range.clone())?
            .iter()
            .zip(self.kinds.get(range)?)
        {
            match kind {
                Line::Blank | Line::Note => {}
                Line::Header { noted } => {
                    let path = header_path(line)?;
                    let header = if *noted {
                        let sep = if line.split("--").next().unwrap_or(line).contains("::") {
                            "::"
                        } else {
                            "."
                        };
                        format!("{}namespace {}", indent_of(line), path.join(sep))
                    } else {
                        (*line).to_owned()
                    };
                    stack.push(blocks.len());
                    let footer = String::new();
                    blocks.push(Block {
                        path,
                        header,
                        footer,
                    });
                }
                Line::Footer { noted } => {
                    blocks.get_mut(stack.pop()?)?.footer = if *noted {
                        format!("{}end", indent_of(line))
                    } else {
                        (*line).to_owned()
                    };
                }
                Line::Code => return None,
            }
        }
        Some(())
    }
}

/// The first and last line (from 0) of an item that shares them with nothing else.
fn own_lines(source: &Source<'_>, extent: &Extent) -> Option<(usize, usize)> {
    let line = |token: usize| source.tokens.get(token).map(|t| t.span.line);
    let (first, last) = (line(extent.start)?, line(extent.end)?);
    let shared = extent.start.checked_sub(1).and_then(line) == Some(first)
        || line(extent.end + 1) == Some(last);
    let from_zero = |line: u32| usize::try_from(line).ok()?.checked_sub(1);
    if shared {
        None
    } else {
        Some((from_zero(first)?, from_zero(last)?))
    }
}

/// `body`, lines as written, without the usual indentation of a namespace body, when the
/// projection puts that back (see [`is_shifted`]). `None` when it is not indented like that.
// @sace-calls unwrap
// @sace-calls is_shifted
fn unindented(body: &str) -> Option<String> {
    let symbol = unwrap(body);
    let [level] = symbol.levels.as_slice() else {
        return symbol.levels.is_empty().then(|| body.to_owned());
    };
    let mut inner = String::with_capacity(symbol.inner.len());
    for line in symbol.inner.split_inclusive('\n') {
        let blank = line.trim().is_empty();
        inner.push_str(if blank {
            line
        } else {
            line.strip_prefix(INDENT)?
        });
    }
    let short = format!("{}\n{inner}{}\n", level.header, level.footer);
    (!level.opens_with_note() && !level.closes_with_note() && is_shifted(&unwrap(&short)))
        .then_some(short)
}

/// The most frequent of the `gaps` between two symbols, the usual one if that is as frequent.
fn common_gap<'a>(gaps: impl Iterator<Item = &'a String>) -> String {
    let mut counts: BTreeMap<&str, usize> = BTreeMap::new();
    for gap in gaps {
        *counts.entry(gap).or_default() += 1;
    }
    let most = counts
        .into_iter()
        .max_by_key(|(gap, count)| (*count, *gap == "\n"));
    most.map_or("\n", |(gap, _)| gap).to_owned()
}

/// The lines of one item, and the blocks around them.
struct Part<'a> {
    /// The blocks open where `head` starts, and those around `code`.
    around: Vec<usize>,
    within: Vec<usize>,
    head: Range<usize>,
    code: &'a [&'a str],
    tail: Range<usize>,
    /// How many of `within` are still open below `tail`.
    left_open: usize,
}

impl Part<'_> {
    /// How many blocks the item shares with the one `above`, when their paths tell otherwise.
    fn shares(&self, above: Option<&Self>, blocks: &[Block]) -> Option<usize> {
        let path = |block: Option<&usize>| blocks.get(*block?).map(|block| &block.path);
        let shared = self.around.len();
        let next = path(self.within.get(shared));
        (next.is_some() && next == path(above?.within.get(shared))).then_some(shared)
    }

    /// The blank lines above the item, and its lines within those of its blocks.
    // @sace-calls blank_lines_above
    // @sace-calls skip_blank_lines
    fn written(&self, lines: &Lines<'_>, blocks: &[Block]) -> Option<(String, String)> {
        let (gap, head) = lines.blank_lines_above(self.head.clone());
        let mut below = lines.skip_blank_lines(self.tail.clone().rev());
        below.reverse();
        let header = |&block: &usize| Some(blocks.get(block)?.header.as_str());
        let footer = |&block: &usize| Some(blocks.get(block)?.footer.as_str());
        let mut body: Vec<&str> = self.around.iter().filter_map(header).collect();
        body.extend(lines.text.get(head)?);
        body.extend(self.code);
        body.extend(below);
        let closed = self.within.iter().take(self.left_open).rev();
        body.extend(closed.filter_map(footer));
        Some((gap, body.join("\n") + "\n"))
    }
}

/// The items at `spans` with the lines around them, and the blocks of the file.
// @sace-calls owned_from
// @sace-calls follow_blocks
fn take_apart<'a>(
    lines: &Lines<'a>,
    spans: &[(usize, usize)],
) -> Option<(Vec<Part<'a>>, Vec<Block>)> {
    let owned = owned_from(lines, spans);
    let (mut stack, mut blocks, mut parts) = (Vec::new(), Vec::new(), Vec::new());
    for (&(first, last), owned) in spans.iter().zip(owned.windows(2)) {
        let around = stack.clone();
        let (head, tail) = (*owned.first()?..first, last + 1..*owned.last()?);
        lines.follow_blocks(head.clone(), &mut stack, &mut blocks)?;
        let within = stack.clone();
        lines.follow_blocks(tail.clone(), &mut stack, &mut blocks)?;
        parts.push(Part {
            around,
            within,
            head,
            code: lines.text.get(first..=last)?,
            tail,
            left_open: stack.len(),
        });
    }
    stack.is_empty().then_some((parts, blocks))
}

/// For each item at `spans`: where the lines that belong to it start, and at the end where the
/// last one's stop. Lines below an item are its own up to the last `end` there.
fn owned_from(lines: &Lines<'_>, spans: &[(usize, usize)]) -> Vec<usize> {
    let mut out = vec![0];
    for (i, &(_, last)) in spans.iter().enumerate() {
        let closes = |at: &usize| matches!(lines.kinds.get(*at), Some(Line::Footer { .. }));
        out.push(match spans.get(i + 1) {
            None => lines.text.len(),
            Some(&(next, _)) => (last + 1..next).rev().find(closes).unwrap_or(last) + 1,
        });
    }
    out
}

/// The text to store for each item of `module` (parsed from `src`), its lines and the comments
/// around it as written, and what these texts do not say about the file. `None` when that would
/// not give back the same items, as when two of them share a line.
// @sace-calls own_lines
// @sace-calls take_apart
// @sace-calls written
// @sace-calls shares
// @sace-calls common_gap
// @sace-calls unindented
// @sace-calls key
// @sace-calls note_empty_blocks
pub(crate) fn written_bodies(src: &str, module: &Module) -> Option<(Vec<String>, FileLayout)> {
    let source = Source::read(src)?;
    let spans: Vec<(usize, usize)> = source
        .extents(module)?
        .iter()
        .map(|extent| own_lines(&source, extent.as_ref()?))
        .collect::<Option<_>>()?;
    let kinds = source.lines.iter().map(|line| line_kind(line)).collect();
    let mut lines = Lines {
        text: &source.lines,
        kinds,
    };
    let mut from = 0;
    for &(first, last) in &spans {
        lines.note_empty_blocks(from..first);
        from = last + 1;
    }
    lines.note_empty_blocks(from..source.lines.len());
    let (parts, blocks) = take_apart(&lines, &spans)?;
    let (mut bodies, mut gaps, mut spots) = (Vec::new(), Vec::new(), Vec::new());
    let mut above = None;
    for part in &parts {
        let (gap, body) = part.written(&lines, &blocks)?;
        bodies.push(body);
        gaps.push(gap);
        spots.push(Spot {
            above: None,
            shares: part.shares(above, &blocks),
        });
        above = Some(part);
    }
    let is_top_use = |at: usize| {
        matches!(module.items.get(at), Some(Item::Use(_)))
            && parts.get(at).is_some_and(|part| part.within.is_empty())
    };
    let joined = |at: usize| at > 0 && is_top_use(at - 1) && is_top_use(at);
    let common = common_gap(
        (1..gaps.len())
            .filter(|at| !joined(*at))
            .filter_map(|at| gaps.get(at)),
    );
    for (at, (spot, gap)) in spots.iter_mut().zip(gaps).enumerate() {
        let usual = if at == 0 || joined(at) { "" } else { &common };
        spot.above = (gap != usual).then_some(gap);
    }
    // Lines are stored without the usual indentation only if all of the file has it.
    let short: Option<Vec<String>> = bodies.iter().map(|body| unindented(body)).collect();
    let as_written = short.is_none();
    let bodies = short.unwrap_or(bodies);
    for (body, item) in bodies.iter().zip(&module.items) {
        let items = vec![item.clone()];
        if !parse_module(body)
            .ok()?
            .eq_ignoring_spans(&Module { items })
        {
            return None;
        }
    }
    // Behind the white space that ends the last line, which is a matter of its symbol. Stored
    // lines end with `\n` whatever the file has.
    let end = src.get(src.trim_end().len()..).unwrap_or_default();
    let end = end.replace("\r\n", "\n");
    let end = end.find('\n').map_or("", |at| &end[at..]);
    let named = |(item, spot): (&Item, Spot)| {
        (spot != Spot::default()).then(|| (key(item.namespace(), &item.qualified_name()), spot))
    };
    let layout = FileLayout {
        as_written,
        gap: (common != "\n").then_some(common),
        end: (end != "\n").then(|| end.to_owned()),
        symbols: module.items.iter().zip(spots).filter_map(named).collect(),
    };
    Some((bodies, layout))
}
