//! The one way SAL tools turn a path into source text and source text into lines: a bounded,
//! no-symlink regular-file read ([`read_regular_source`]), one leading UTF-8 BOM dropped
//! ([`strip_bom`]), and lines split exactly where the lexer counts them ([`split_lines`]), so
//! file-relative diagnostics, `-g` locations and `sal fmt` comment placement never drift.

use super::scan::is_line_break;
use std::io::{self, Read};

/// Largest source file any SAL tool reads (16 MiB, far beyond any real module): a bounded read
/// never exhausts memory, whatever the path turns out to be.
pub const MAX_SOURCE_BYTES: u64 = 16 << 20;

/// `src` without one leading UTF-8 byte order mark (an encoding marker, not SAL text).
#[must_use]
pub fn strip_bom(src: &str) -> &str {
    src.strip_prefix('\u{FEFF}').unwrap_or(src)
}

/// The lines of `src`, split exactly where the lexer starts a new line: at `\n`, `\r\n` (once), a
/// lone `\r`, and VT, FF, FS, GS, RS, NEL, LS and PS. Like [`str::lines`], a final line break ends
/// the last line instead of starting an empty one, so lexer line `k` (1-based, as in every
/// [`Span`](crate::ast::Span)) is `split_lines(src)[k - 1]`.
// @sace-calls is_line_break
#[must_use]
pub fn split_lines(src: &str) -> Vec<&str> {
    let mut lines = Vec::new();
    let mut start = 0;
    let mut chars = src.char_indices().peekable();
    while let Some((at, c)) = chars.next() {
        if !is_line_break(c) {
            continue;
        }
        lines.push(src.get(start..at).unwrap_or_default());
        if c == '\r' {
            chars.next_if(|&(_, next)| next == '\n');
        }
        start = chars.peek().map_or(src.len(), |&(next, _)| next);
    }
    if start < src.len() {
        lines.push(src.get(start..).unwrap_or_default());
    }
    lines
}

/// How many lines [`split_lines`] finds: the number of lexer line breaks, plus one when the text
/// after the last break is not empty.
// @sace-calls split_lines
#[must_use]
pub fn count_lines(src: &str) -> usize {
    split_lines(src).len()
}

/// Why a path that is not a regular file is refused.
pub const NOT_REGULAR_SOURCE: &str = "expected a regular .sal file (no symlinks, FIFOs, sockets or devices)";

/// The one source-file reader. `sal-core` itself does no file I/O, so the caller passes what the
/// file system reports: `path_is_file` and `path_len` from link-free metadata of the path
/// (`fs::symlink_metadata`, never `fs::metadata`), and `open`, which opens the path and says
/// whether the opened handle is a regular file. The text is returned only for a regular file of at
/// most [`MAX_SOURCE_BYTES`]: links (an in-place rewrite would replace them, an import could leave
/// its root), FIFOs, sockets, devices and directories are refused before `open` (they can block
/// forever or never end), and the opened handle is checked again and read with a byte cap in case
/// the path changed in between.
pub fn read_regular_source<R: Read>(
    path_is_file: bool,
    path_len: u64,
    open: impl FnOnce() -> io::Result<(R, bool)>,
) -> Result<String, String> {
    let too_large = || format!("file is larger than the {MAX_SOURCE_BYTES}-byte source limit");
    if !path_is_file {
        return Err(NOT_REGULAR_SOURCE.to_owned());
    }
    if path_len > MAX_SOURCE_BYTES {
        return Err(too_large());
    }
    let (file, opened_is_file) = open().map_err(|e| e.to_string())?;
    if !opened_is_file {
        return Err(NOT_REGULAR_SOURCE.to_owned());
    }
    let mut src = String::new();
    file.take(MAX_SOURCE_BYTES + 1).read_to_string(&mut src).map_err(|e| e.to_string())?;
    if !u64::try_from(src.len()).is_ok_and(|len| len <= MAX_SOURCE_BYTES) {
        return Err(too_large());
    }
    Ok(src)
}

#[cfg(test)]
mod tests {
    use super::{MAX_SOURCE_BYTES, NOT_REGULAR_SOURCE, count_lines, read_regular_source, split_lines, strip_bom};
    use crate::lexer::{TokenKind, tokenize};
    use std::cell::Cell;
    use std::io::{self, Cursor};

    const BREAKS: [&str; 11] = ["\n", "\r\n", "\r", "\u{0b}", "\u{0c}", "\u{1c}", "\u{1d}", "\u{1e}", "\u{85}", "\u{2028}", "\u{2029}"];

    /// The lexer's `Eof` line: one more than the line breaks it counted.
    fn lexer_lines(src: &str) -> usize {
        let tokens = tokenize(src).unwrap_or_default();
        let eof = tokens.iter().find(|t| t.kind == TokenKind::Eof).map_or(0, |t| t.span.line);
        usize::try_from(eof).unwrap_or(0)
    }

    #[test]
    fn every_lexer_line_break_splits_once() {
        for brk in BREAKS {
            let src = format!("x{brk}y{brk}{brk}z");
            assert_eq!(split_lines(&src), ["x", "y", "", "z"], "{brk:?}");
            assert_eq!(count_lines(&src), lexer_lines(&src), "{brk:?}");
            let closed = format!("x{brk}y{brk}");
            assert_eq!(count_lines(&closed) + 1, lexer_lines(&closed), "{brk:?}");
        }
    }

    #[test]
    fn mixed_breaks_match_the_lexer() {
        let src = "a\r\r\nb\n\rc\u{2028}\r\n";
        assert_eq!(split_lines(src), ["a", "", "b", "", "c", ""]);
        assert_eq!(count_lines(src) + 1, lexer_lines(src));
        assert!(split_lines("").is_empty());
        assert_eq!(split_lines("\n"), [""]);
    }

    #[test]
    fn one_leading_bom_is_dropped() {
        assert_eq!(strip_bom("\u{FEFF}\u{FEFF}x"), "\u{FEFF}x");
        assert_eq!(strip_bom("x\u{FEFF}"), "x\u{FEFF}");
        assert_eq!(lexer_lines("\u{FEFF}x\ny"), 2);
    }

    /// `read_regular_source` over an in-memory file; also says whether it opened the file at all.
    fn read(is_file: bool, len: u64, opened_is_file: bool, body: Vec<u8>) -> (Result<String, String>, bool) {
        let opened = Cell::new(false);
        let result = read_regular_source(is_file, len, || {
            opened.set(true);
            Ok::<_, io::Error>((Cursor::new(body), opened_is_file))
        });
        (result, opened.get())
    }

    #[test]
    fn reader_refuses_special_swapped_and_oversized_files() {
        let cap = usize::try_from(MAX_SOURCE_BYTES).unwrap_or(usize::MAX);
        assert_eq!(read(false, 3, true, b"abc".to_vec()), (Err(NOT_REGULAR_SOURCE.to_owned()), false), "never opened");
        let (big, opened) = read(true, MAX_SOURCE_BYTES + 1, true, Vec::new());
        assert!(!opened && big.is_err_and(|e| e.contains("larger than")), "refused by its declared size");
        assert_eq!(read(true, 3, false, b"abc".to_vec()), (Err(NOT_REGULAR_SOURCE.to_owned()), true), "swapped after the check");
        let (grown, _) = read(true, 3, true, vec![b'\n'; cap + 1]);
        assert!(grown.is_err_and(|e| e.contains("larger than")), "grew after the check");
        assert_eq!(read(true, 3, true, vec![b'\n'; cap]).0.map(|s| s.len()), Ok(cap));
        assert!(read(true, 2, true, vec![0xC3, 0x28]).0.is_err(), "not UTF-8");
        assert_eq!(read(true, 6, true, "\u{FEFF}abc".into()).0, Ok("\u{FEFF}abc".to_owned()), "raw text keeps its BOM");
    }
}
