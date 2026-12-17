//! Output-directory safety for `sal build --target web`.
//!
//! The output directory is resolved (never through a symbolic link) and rejected when it is, or
//! contains, a protected input (the workspace root, a compiled source, the runtime, an asset)
//! before anything is written. The whole bundle is then written into a fresh sibling staging
//! directory (`<parent>/.sal-web-staging-<pid>-<n>`), which is removed on any error, so a failed
//! build leaves no partial output. Only after every file succeeded does [`Staging::commit`] swap
//! it into place: an existing output directory must be empty or a previous bundle (it holds a
//! `web-manifest.json`) and is replaced whole, which drops stale files of an older build.

use std::fs;
use std::io::ErrorKind;
use std::path::{Component, Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

const PREVIOUS_BUNDLE_MARKER: &str = "web-manifest.json";
const MAX_SIBLING_ATTEMPTS: u32 = 64;

static SIBLING_SEQ: AtomicU64 = AtomicU64::new(0);

/// The canonical output directory and whether it already exists.
pub(super) struct OutDir {
    pub(super) path: PathBuf,
    exists: bool,
}

/// Whether existing directory `dir` is empty or a previous `sal build --target web` bundle.
fn replaceable(dir: &Path) -> Result<bool, String> {
    let mut entries = fs::read_dir(dir).map_err(|e| format!("`{}`: {e}", dir.display()))?;
    if entries.next().is_none() {
        return Ok(true);
    }
    Ok(fs::symlink_metadata(dir.join(PREVIOUS_BUNDLE_MARKER)).is_ok_and(|m| m.is_file()))
}

/// Resolves `-o <out>` to a canonical path (creating only its missing parent directories); an
/// existing output must be a real directory.
pub(super) fn resolve_out(out: &Path) -> Result<OutDir, String> {
    match fs::symlink_metadata(out) {
        Ok(meta) if meta.is_dir() => {
            let path = out.canonicalize().map_err(|e| format!("`{}`: {e}", out.display()))?;
            if path.parent().is_none() {
                return Err(format!("output directory `{}` cannot be the file-system root", out.display()));
            }
            Ok(OutDir { path, exists: true })
        }
        Ok(_) => Err(format!("output `{}` exists and is not a directory (or is a symbolic link)", out.display())),
        Err(e) if e.kind() == ErrorKind::NotFound => {
            let abs = std::path::absolute(out).map_err(|e| format!("`{}`: {e}", out.display()))?;
            let (Some(parent), Some(name)) = (abs.parent(), abs.file_name()) else {
                return Err(format!("output `{}` must name a directory", out.display()));
            };
            fs::create_dir_all(parent).map_err(|e| format!("cannot create `{}`: {e}", parent.display()))?;
            let parent = parent.canonicalize().map_err(|e| format!("`{}`: {e}", parent.display()))?;
            Ok(OutDir { path: parent.join(name), exists: false })
        }
        Err(e) => Err(format!("`{}`: {e}", out.display())),
    }
}

// @sace-calls replaceable
/// Rejects an output directory that is, or contains, any `protected` canonical path, and an
/// existing one that is neither empty nor a previous bundle.
pub(super) fn guard_out(out: &OutDir, protected: &[PathBuf]) -> Result<(), String> {
    if let Some(hit) = protected.iter().find(|p| p.starts_with(&out.path)) {
        return Err(format!(
            "output directory `{}` is or contains the input `{}` (the workspace root, a source, the runtime or an asset); choose a dedicated output directory such as `dist`",
            out.path.display(),
            hit.display()
        ));
    }
    if out.exists && !replaceable(&out.path)? {
        return Err(format!(
            "output directory `{}` is not empty and holds no previous web bundle (`{PREVIOUS_BUNDLE_MARKER}`); refusing to replace it (choose a dedicated directory such as `dist`)",
            out.path.display()
        ));
    }
    Ok(())
}

/// A fresh, not yet existing sibling path `<parent>/.sal-web-<kind>-<pid>-<n>`.
fn fresh_sibling(parent: &Path, kind: &str) -> Result<PathBuf, String> {
    for _ in 0..MAX_SIBLING_ATTEMPTS {
        let n = SIBLING_SEQ.fetch_add(1, Ordering::Relaxed);
        let path = parent.join(format!(".sal-web-{kind}-{}-{n}", std::process::id()));
        match fs::symlink_metadata(&path) {
            Err(e) if e.kind() == ErrorKind::NotFound => return Ok(path),
            Err(e) => return Err(format!("`{}`: {e}", path.display())),
            Ok(_) => {}
        }
    }
    Err(format!("cannot pick a fresh `.sal-web-{kind}-*` directory in `{}`", parent.display()))
}

/// A staging directory beside the output; removed on drop unless committed.
pub(super) struct Staging {
    dir: PathBuf,
    committed: bool,
}

impl Staging {
    // @sace-calls fresh_sibling
    /// Creates an empty staging directory next to `out`.
    pub(super) fn create(out: &OutDir) -> Result<Self, String> {
        let parent = out.path.parent().ok_or_else(|| format!("output directory `{}` has no parent", out.path.display()))?;
        for _ in 0..MAX_SIBLING_ATTEMPTS {
            let dir = fresh_sibling(parent, "staging")?;
            match fs::create_dir(&dir) {
                Ok(()) => return Ok(Self { dir, committed: false }),
                Err(e) if e.kind() == ErrorKind::AlreadyExists => {}
                Err(e) => return Err(format!("cannot create staging directory `{}`: {e}", dir.display())),
            }
        }
        Err(format!("cannot create a staging directory in `{}`", parent.display()))
    }

    pub(super) fn path(&self) -> &Path {
        &self.dir
    }

    // @sace-calls fresh_sibling
    /// Swaps the finished bundle into `out`, replacing (then deleting) a previous bundle; on a
    /// failed swap the previous bundle is put back.
    pub(super) fn commit(mut self, out: &OutDir) -> Result<(), String> {
        let swap_err = |e: std::io::Error| format!("cannot move the bundle into `{}`: {e}", out.path.display());
        if !out.exists {
            fs::rename(&self.dir, &out.path).map_err(swap_err)?;
            self.committed = true;
            return Ok(());
        }
        let parent = out.path.parent().ok_or_else(|| format!("output directory `{}` has no parent", out.path.display()))?;
        let previous = fresh_sibling(parent, "previous")?;
        fs::rename(&out.path, &previous).map_err(swap_err)?;
        if let Err(e) = fs::rename(&self.dir, &out.path) {
            let _ = fs::rename(&previous, &out.path);
            return Err(swap_err(e));
        }
        self.committed = true;
        fs::remove_dir_all(&previous).map_err(|e| format!("built `{}` but cannot remove the previous bundle `{}`: {e}", out.path.display(), previous.display()))
    }
}

impl Drop for Staging {
    fn drop(&mut self) {
        if !self.committed {
            let _ = fs::remove_dir_all(&self.dir);
        }
    }
}

/// Creates `base/rel` one component at a time; every existing component must be a real
/// directory (never a symbolic link).
pub(super) fn ensure_dir(base: &Path, rel: &Path) -> Result<PathBuf, String> {
    let mut cur = base.to_path_buf();
    for comp in rel.components() {
        let Component::Normal(seg) = comp else { continue };
        cur.push(seg);
        match fs::symlink_metadata(&cur) {
            Ok(meta) if meta.is_dir() => {}
            Ok(_) => return Err(format!("output `{}` exists and is not a directory (or is a symbolic link)", cur.display())),
            Err(e) if e.kind() == ErrorKind::NotFound => fs::create_dir(&cur).map_err(|e| format!("cannot create `{}`: {e}", cur.display()))?,
            Err(e) => return Err(format!("`{}`: {e}", cur.display())),
        }
    }
    Ok(cur)
}

/// Rejects writing through an existing symbolic link or over a non-file.
fn check_dest(path: &Path) -> Result<(), String> {
    match fs::symlink_metadata(path) {
        Ok(meta) if meta.is_file() => Ok(()),
        Ok(_) => Err(format!("output `{}` exists and is not a regular file (or is a symbolic link)", path.display())),
        Err(e) if e.kind() == ErrorKind::NotFound => Ok(()),
        Err(e) => Err(format!("`{}`: {e}", path.display())),
    }
}

// @sace-calls check_dest
pub(super) fn write_file(path: &Path, bytes: &[u8]) -> Result<(), String> {
    check_dest(path)?;
    fs::write(path, bytes).map_err(|e| format!("error writing `{}`: {e}", path.display()))
}

// @sace-calls check_dest
/// Copies `src` to `dest`, refusing to copy a file onto itself (which would truncate it).
pub(super) fn copy_file(src: &Path, dest: &Path) -> Result<(), String> {
    check_dest(dest)?;
    let src_canon = src.canonicalize().map_err(|e| format!("`{}`: {e}", src.display()))?;
    if dest.canonicalize().is_ok_and(|d| d == src_canon) {
        return Err(format!("refusing to copy `{}` onto itself", src.display()));
    }
    fs::copy(&src_canon, dest).map(drop).map_err(|e| format!("cannot copy `{}`: {e}", src.display()))
}
