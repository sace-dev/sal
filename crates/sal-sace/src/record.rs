//! What a file looks like beyond the text of its symbols.
//!
//! A symbol's text is its lines of the file, as `read` shows them and a writer sends them back.
//! What they do not say stands in one line of the container's header, where no edit of a symbol
//! comes by: the space between symbols, and that the lines have the indentation of the file and
//! not the usual one. A file in the usual layout has no such line.

use sace_model::{Container, SymbolVersion};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

/// Starts the line. Policies about imports take one that starts so for a comment.
const TAG: &str = "# sal-layout ";

/// The layout of one file, as far as it is not the usual one.
#[derive(Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default)]
pub(crate) struct FileLayout {
    /// The stored lines have the indentation of the file, also when that is none.
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub as_written: bool,
    /// The blank lines between two symbols, when that is not one without white space.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub gap: Option<String>,
    /// What ends the file, when that is not one line break.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub end: Option<String>,
    /// By [`key`].
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    pub symbols: BTreeMap<String, Spot>,
}

/// What is unusual about the place of one symbol.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default)]
pub(crate) struct Spot {
    /// The blank lines above it, when they are not those of the file.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub above: Option<String>,
    /// How many of the outer blocks are shared with the symbol above, when the one after them is
    /// a block of its own though its path is the same.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub shares: Option<usize>,
}

/// What a symbol is called in its file, whatever its id is.
pub(crate) fn key(namespace: &str, name: &str) -> String {
    format!("{namespace}:{name}")
}

impl FileLayout {
    /// The header lines of a container with this layout.
    pub(crate) fn header(&self) -> Result<Vec<String>, String> {
        if *self == Self::default() {
            return Ok(Vec::new());
        }
        let text = serde_json::to_string(self).map_err(|e| e.to_string())?;
        Ok(vec![format!("{TAG}{text}")])
    }

    /// The layout `container` records.
    ///
    /// # Errors
    /// When it has several, as after a merge of two, or one that is not readable: a guess would
    /// change lines nobody edited.
    pub(crate) fn of(container: &Container) -> Result<Self, String> {
        let mut lines = container
            .external_imports
            .iter()
            .filter_map(|line| line.strip_prefix(TAG));
        let Some(line) = lines.next() else {
            return Ok(Self::default());
        };
        let path = &container.path_meta;
        if lines.next().is_some() {
            return Err(format!(
                "`{path}` has two recorded layouts; write the whole file again"
            ));
        }
        serde_json::from_str(line)
            .map_err(|e| format!("the recorded layout of `{path}` is not readable: {e}"))
    }

    /// What is recorded for each of `members`, in order. A renamed symbol is found by its id,
    /// which still has the old name, unless another one has that name now.
    // @sace-calls key
    pub(crate) fn spots(&self, members: &[&SymbolVersion]) -> Vec<Spot> {
        if self.symbols.is_empty() {
            return vec![Spot::default(); members.len()];
        }
        let names: Vec<String> = members
            .iter()
            .map(|sv| key(&sv.namespace, &sv.display_name))
            .collect();
        let taken: BTreeSet<&str> = names.iter().map(String::as_str).collect();
        let spot = |(sv, name): (&&SymbolVersion, &String)| {
            let first_name = sv
                .symbol_id
                .strip_prefix("sal:")
                .or_else(|| sv.symbol_id.strip_prefix("spur:"))
                .filter(|id| !taken.contains(id));
            let found = first_name.and_then(|id| self.symbols.get(id));
            found
                .or_else(|| self.symbols.get(name))
                .cloned()
                .unwrap_or_default()
        };
        members.iter().zip(&names).map(spot).collect()
    }
}
