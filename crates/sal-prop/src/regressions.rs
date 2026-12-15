//! `.sal-cache/regressions/`: failing (shrunk) choice tapes persisted per law and replayed
//! before any new case, so a once-found bug is re-checked first on every later run.
//!
//! One file per law, named by the first 16 hex digits of
//! `SHA-256("<law name>(<param signature>)")`:
//!
//! ```text
//! # sal-prop regressions
//! law <law name>(<param signature>)
//! tape 1,0,17
//! ```
//!
//! The `law` header must match exactly (a changed parameter type invalidates old tapes);
//! malformed lines (bad numbers, invalid UTF-8) are skipped one by one, keeping the valid tapes.
//! Symlinked store directories or entry files are refused on both reads and writes.

use crate::PropLaw;
use crate::generate::param_signature;
use crate::rng::ChoiceTape;
use sha2::{Digest, Sha256};
use std::fmt::Write as _;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

/// Distinguishes temp files of concurrent writers in one process.
static REGRESS_TMP: AtomicU64 = AtomicU64::new(0);

/// Directory of persisted regression tapes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RegressionStore {
    dir: PathBuf,
}

/// `<law name>(<param signature>)`: the identity a regression file is valid for.
fn prop_law_identity(law: &PropLaw<'_>) -> String {
    format!("{}({})", law.name, param_signature(law.params))
}

/// Refuses `path` when it or any component from `root` down to it is a symlink.
fn prop_no_symlinks(root: &Path, path: &Path) -> io::Result<()> {
    let rest = path
        .strip_prefix(root)
        .map_err(|_| io::Error::new(io::ErrorKind::PermissionDenied, format!("{} is outside {}", path.display(), root.display())))?;
    let mut at = root.to_path_buf();
    for part in std::iter::once(None).chain(rest.components().map(Some)) {
        if let Some(c) = part {
            at.push(c);
        }
        if fs::symlink_metadata(&at).is_ok_and(|m| m.file_type().is_symlink()) {
            return Err(io::Error::new(io::ErrorKind::PermissionDenied, format!("{} is a symlink (refused)", at.display())));
        }
    }
    Ok(())
}

impl RegressionStore {
    #[must_use]
    pub fn new(dir: impl Into<PathBuf>) -> Self {
        Self { dir: dir.into() }
    }

    /// The store of a SAL source file: `<file dir>/.sal-cache/regressions`.
    #[must_use]
    pub fn for_source(sal_file: &Path) -> Self {
        let parent = sal_file.parent().unwrap_or_else(|| Path::new("."));
        Self::new(parent.join(".sal-cache").join("regressions"))
    }

    #[must_use]
    pub fn dir(&self) -> &Path {
        &self.dir
    }

    // @sace-calls prop_law_identity
    /// The file holding `law`'s tapes.
    #[must_use]
    pub fn path_for(&self, law: &PropLaw<'_>) -> PathBuf {
        let digest = Sha256::digest(prop_law_identity(law).as_bytes());
        let mut name = String::with_capacity(16);
        for byte in digest.iter().take(8) {
            let _ = write!(name, "{byte:02x}");
        }
        self.dir.join(name)
    }

    // @sace-calls path_for
    // @sace-calls prop_law_identity
    // @sace-calls prop_no_symlinks
    // @sace-calls parse_text
    /// Every stored tape of `law`, in file order (empty when there is no valid file or a
    /// symlink is encountered).
    #[must_use]
    pub fn load(&self, law: &PropLaw<'_>) -> Vec<ChoiceTape> {
        let path = self.path_for(law);
        if prop_no_symlinks(&self.dir, &path).is_err() {
            return Vec::new();
        }
        let Ok(bytes) = fs::read(&path) else { return Vec::new() };
        let header = format!("law {}", prop_law_identity(law));
        let lines: Vec<&str> = bytes.split(|b| *b == b'\n').filter_map(|l| std::str::from_utf8(l).ok()).collect();
        if !lines.iter().any(|l| l.trim_end() == header) {
            return Vec::new();
        }
        lines.iter().filter_map(|l| l.strip_prefix("tape ")).filter_map(ChoiceTape::parse_text).collect()
    }

    // @sace-calls load
    // @sace-calls path_for
    // @sace-calls prop_law_identity
    // @sace-calls prop_no_symlinks
    // @sace-calls to_text
    /// Appends `tape` to `law`'s file (creating the directory and file); a tape already stored
    /// is not duplicated. The file is replaced atomically (temp file + rename), refusing
    /// symlinked directories or target files.
    ///
    /// # Errors
    /// Returns the I/O error if a symlink is encountered or the directory / file cannot be written.
    pub fn save(&self, law: &PropLaw<'_>, tape: &ChoiceTape) -> io::Result<()> {
        let path = self.path_for(law);
        prop_no_symlinks(&self.dir, &path)?;
        let mut tapes = self.load(law);
        if tapes.contains(tape) {
            return Ok(());
        }
        tapes.push(tape.clone());
        let mut text = format!("# sal-prop regressions\nlaw {}\n", prop_law_identity(law));
        for t in &tapes {
            let _ = writeln!(text, "tape {}", t.to_text());
        }
        fs::create_dir_all(&self.dir)?;
        prop_no_symlinks(&self.dir, &path)?;
        let n = REGRESS_TMP.fetch_add(1, Ordering::Relaxed);
        let tmp = self.dir.join(format!(".tmp{}-{n}", std::process::id()));
        fs::write(&tmp, text).and_then(|()| fs::rename(&tmp, &path)).inspect_err(|_| {
            let _ = fs::remove_file(&tmp);
        })
    }
}
