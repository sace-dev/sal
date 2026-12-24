//! Projecting SACE containers back to `.sal` source text. Neighbouring symbols that share their
//! outer `namespace <path> ... end` lines are printed inside one such block.

use crate::record::{FileLayout, Spot};
use crate::wrapper::{Level, Unwrapped, is_shifted, push_lines, split_blank_lines, unwrap};
use sace_model::{ContainerId, ProjectedContainer, Snapshot, SymbolMapEntry};
use sal_core::lexer::count_lines;
use std::collections::BTreeMap;

/// A namespace block the text is inside of, closed by the last symbol in it.
struct Open {
    path: Vec<String>,
    footer: String,
    after: String,
    /// Whether a comment stands at this `end` or at one around it, so that the last symbol owns
    /// all lines from here to there.
    noted: bool,
}

impl Open {
    /// The blocks of `levels` that are inside `outer`.
    // @sace-calls closes_with_note
    fn all(outer: &[Self], levels: &[Level<'_>]) -> Vec<Self> {
        let mut noted = outer.last().is_some_and(|block| block.noted);
        let block = |level: &Level<'_>| {
            noted |= level.closes_with_note();
            Self {
                path: level.path.clone(),
                footer: level.footer.to_owned(),
                after: level.after.to_owned(),
                noted,
            }
        };
        levels.iter().map(block).collect()
    }
}

/// The text so far, the lines in it, and the blocks around its end.
#[derive(Default)]
struct Printer {
    text: String,
    lines: usize,
    counted: usize,
    open: Vec<Open>,
    entries: Vec<SymbolMapEntry>,
}

impl Printer {
    /// How many lines stand before byte `at`, counted exactly as the lexer counts them
    /// (`str::lines` misses a lone `\r`).
    fn lines_before(&mut self, at: usize) -> Result<u32, String> {
        self.lines += count_lines(self.text.get(self.counted..at).unwrap_or_default());
        self.counted = at;
        u32::try_from(self.lines).map_err(|_| "too many lines".to_owned())
    }

    /// Closes the blocks inside the outer `keep`. Comments at an `end` belong to the last symbol.
    // @sace-calls push_lines
    fn close(&mut self, keep: usize) {
        while self.open.len() > keep {
            let Some(block) = self.open.pop() else { break };
            push_lines(&mut self.text, &block.footer, false);
            if block.noted || !self.open.is_empty() {
                push_lines(&mut self.text, &block.after, false);
            }
            if block.noted
                && let Some(entry) = self.entries.last_mut()
            {
                entry.end_byte = self.text.len();
            }
        }
    }

    /// Prints the lines that open `levels`, and returns where the first one with a comment starts.
    // @sace-calls all
    // @sace-calls opens_with_note
    // @sace-calls push_lines
    fn open(&mut self, levels: &[Level<'_>]) -> Option<usize> {
        let mut noted = None;
        self.open.extend(Open::all(&self.open, levels));
        for level in levels {
            if level.opens_with_note() {
                noted.get_or_insert(self.text.len());
            }
            push_lines(&mut self.text, level.before, false);
            push_lines(&mut self.text, level.header, false);
        }
        noted
    }

    // @sace-calls all
    // @sace-calls opens_with_note
    // @sace-calls push_lines
    // @sace-calls split_blank_lines
    // @sace-calls lines_before
    fn symbol(
        &mut self,
        id: &str,
        symbol: &Unwrapped<'_>,
        spot: &Spot,
        usual_gap: &str,
        shifted: bool,
    ) -> Result<(), String> {
        let shared = self
            .open
            .iter()
            .zip(&symbol.levels)
            .take_while(|(open, level)| {
                !open.noted && !level.opens_with_note() && open.path == level.path
            })
            .take(spot.shares.unwrap_or(usize::MAX))
            .count();
        self.close(shared);
        self.open = Open::all(&[], symbol.levels.get(..shared).unwrap_or_default());
        let usual_gap = if self.text.is_empty() { "" } else { usual_gap };
        self.text
            .push_str(spot.above.as_deref().unwrap_or(usual_gap));
        let noted = self.open(symbol.levels.get(shared..).unwrap_or_default());
        let (above, lines, below) = split_blank_lines(symbol.inner);
        push_lines(&mut self.text, above, false);
        let start_byte = noted.unwrap_or(self.text.len());
        let line_offset = self.lines_before(start_byte)?;
        push_lines(&mut self.text, lines, shifted);
        let end_byte = self.text.len();
        push_lines(&mut self.text, below, false);
        self.entries.push(SymbolMapEntry {
            start_byte,
            end_byte,
            symbol_id: Some(id.to_owned()),
            line_offset,
        });
        Ok(())
    }
}

/// Project one container to `.sal` text and exact per-symbol byte/line map entries.
// @sace-calls of
// @sace-calls spots
// @sace-calls unwrap
// @sace-calls is_shifted
// @sace-calls symbol
// @sace-calls close
pub fn render_container_projection(
    snapshot: &Snapshot,
    container_id: &ContainerId,
) -> Result<ProjectedContainer, String> {
    let ctr = snapshot
        .containers
        .get(container_id)
        .ok_or_else(|| format!("unknown container `{container_id}`"))?;
    let layout = FileLayout::of(ctr)?;
    let members: Vec<_> = ctr
        .members
        .iter()
        .filter_map(|id| snapshot.symbols.get(id).filter(|sv| sv.alive))
        .collect();
    let mut printer = Printer::default();
    let mut prev_top_use = false;
    for (sv, spot) in members.iter().zip(layout.spots(&members)) {
        let symbol = unwrap(&sv.body);
        let is_top_use = sv.kind == "use" && symbol.levels.is_empty();
        let usual_gap = if prev_top_use && is_top_use {
            ""
        } else {
            layout.gap.as_deref().unwrap_or("\n")
        };
        let shifted = !layout.as_written && is_shifted(&symbol);
        printer.symbol(&sv.symbol_id, &symbol, &spot, usual_gap, shifted)?;
        prev_top_use = is_top_use;
    }
    printer.close(0);
    if let Some(end) = layout.end.filter(|_| printer.text.ends_with('\n')) {
        printer.text.pop();
        if let Some(entry) = printer.entries.last_mut() {
            let kept = printer.text.len() + usize::from(end.starts_with('\n'));
            entry.end_byte = entry.end_byte.min(kept);
        }
        printer.text.push_str(&end);
    }
    let files = BTreeMap::from([(ctr.path_meta.clone(), printer.text)]);
    let maps = BTreeMap::from([(ctr.path_meta.clone(), printer.entries)]);
    Ok(ProjectedContainer { files, maps })
}

/// How many lines of the stored `body` stand above the ones its map entry starts with.
// @sace-calls unwrap
// @sace-calls split_blank_lines
pub(crate) fn lines_above_entry(body: &str) -> usize {
    let symbol = unwrap(body);
    let noted = symbol.levels.iter().find(|level| level.opens_with_note());
    let start = noted.map_or_else(
        || symbol.inner_start + split_blank_lines(symbol.inner).0.len(),
        |level| level.start,
    );
    count_lines(body.get(..start).unwrap_or_default())
}
