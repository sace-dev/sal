//! `sal fmt [--check] [--stdout] <path>...`: canonical, byte-deterministic SAL formatting.
//!
//! Output is `sal_core::parser::pretty_print_module(parse(src))` plus a final newline, with every `--`
//! comment re-inserted next to the code it annotates ([`comments`]). The result must re-parse to the
//! same AST, keep exactly the same comments in order, and be a fixed point of a second run; otherwise
//! the file is refused (exit `2`) and left unchanged. Exit codes: `0` formatted, `1` differs under
//! `--check`, `2` error.

use sal_core::parser::{parse_module, pretty_print_module};
use std::fs;
use std::io::{self, Write as _};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

mod comments;

const FMT_USAGE: &str = "usage: sal fmt [--check] [--stdout] <path>...";

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    InPlace,
    Check,
    Stdout,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Outcome {
    Clean,
    Differs,
    Error,
}

impl Outcome {
    fn code(self) -> u8 {
        match self {
            Self::Clean => 0,
            Self::Differs => 1,
            Self::Error => 2,
        }
    }
}

/// A located formatting failure, printed as `path:line:col: message`.
struct FmtError {
    line: u32,
    col: u32,
    message: String,
}

// @sace-calls parse_fmt_args
// @sace-calls collect_inputs
// @sace-calls fmt_file
// @sace-calls code
pub fn cmd_fmt(args: &[String]) -> ExitCode {
    let (mode, inputs) = match parse_fmt_args(args) {
        Ok(parsed) => parsed,
        Err(message) => {
            eprintln!("error: {message}\n{FMT_USAGE}");
            return ExitCode::from(Outcome::Error.code());
        }
    };
    let (files, mut worst) = collect_inputs(&inputs);
    for file in &files {
        worst = worst.max(fmt_file(file, mode));
    }
    ExitCode::from(worst.code())
}

fn parse_fmt_args(args: &[String]) -> Result<(Mode, Vec<PathBuf>), String> {
    let (mut check, mut stdout) = (false, false);
    let mut inputs = Vec::new();
    for arg in args {
        match arg.as_str() {
            "--check" => check = true,
            "--stdout" => stdout = true,
            flag if flag.starts_with('-') => return Err(format!("unknown option `{flag}`")),
            path => inputs.push(PathBuf::from(path)),
        }
    }
    if inputs.is_empty() {
        return Err("no input paths".to_owned());
    }
    let mode = match (check, stdout) {
        (true, true) => return Err("`--check` and `--stdout` cannot be combined".to_owned()),
        (true, false) => Mode::Check,
        (false, true) => Mode::Stdout,
        (false, false) => Mode::InPlace,
    };
    Ok((mode, inputs))
}

/// Expands directories to their `.sal` files (recursive, sorted); files are kept in argument order.
// @sace-calls walk_dir
fn collect_inputs(inputs: &[PathBuf]) -> (Vec<PathBuf>, Outcome) {
    let mut files = Vec::new();
    let mut outcome = Outcome::Clean;
    for input in inputs {
        match fs::symlink_metadata(input) {
            Ok(meta) if meta.is_dir() => {
                if let Err(error) = walk_dir(input, &mut files) {
                    eprintln!("{}: error: {error}", input.display());
                    outcome = Outcome::Error;
                }
            }
            Ok(_) => files.push(input.clone()),
            Err(error) => {
                eprintln!("{}: error: {error}", input.display());
                outcome = Outcome::Error;
            }
        }
    }
    (files, outcome)
}

fn walk_dir(dir: &Path, out: &mut Vec<PathBuf>) -> io::Result<()> {
    let mut entries = fs::read_dir(dir)?
        .map(|entry| entry.map(|e| e.path()))
        .collect::<io::Result<Vec<_>>>()?;
    entries.sort();
    for path in entries {
        let meta = fs::symlink_metadata(&path)?;
        if meta.is_dir() {
            walk_dir(&path, out)?;
        } else if path.extension().is_some_and(|ext| ext == "sal") {
            out.push(path);
        }
    }
    Ok(())
}

// @sace-calls read_source_file
// @sace-calls strip_bom
// @sace-calls format_source
// @sace-calls write_atomic
fn fmt_file(path: &Path, mode: Mode) -> Outcome {
    let shown = path.display();
    let src = match crate::source::read_source_file(path) {
        Ok(src) => src,
        Err(error) => {
            eprintln!("{shown}: error: {error}");
            return Outcome::Error;
        }
    };
    // A leading UTF-8 BOM is not SAL text (the lexer drops it too); the canonical form has none.
    let formatted = match format_source(sal_core::lexer::strip_bom(&src)) {
        Ok(formatted) => formatted,
        Err(FmtError { line, col, message }) => {
            eprintln!("{shown}:{line}:{col}: {message}");
            return Outcome::Error;
        }
    };
    let changed = formatted != src;
    match mode {
        Mode::Stdout => {
            crate::output::write(format_args!("{formatted}"));
            Outcome::Clean
        }
        Mode::Check if changed => {
            crate::output::line!("would reformat {shown}");
            Outcome::Differs
        }
        Mode::InPlace if changed => match write_atomic(path, &formatted) {
            Ok(()) => Outcome::Clean,
            Err(error) => {
                eprintln!("{shown}: error: cannot write formatted file: {error}");
                Outcome::Error
            }
        },
        Mode::Check | Mode::InPlace => Outcome::Clean,
    }
}

/// Formats once, then again: comment placement must already be a fixed point (`fmt(fmt(x)) == fmt(x)`).
// @sace-calls format_once
fn format_source(src: &str) -> Result<String, FmtError> {
    let once = format_once(src)?;
    if format_once(&once)? != once {
        return Err(internal("comment placement is not stable under a second `sal fmt`"));
    }
    Ok(once)
}

fn internal(what: &str) -> FmtError {
    FmtError { line: 1, col: 1, message: format!("internal formatter error: {what}; file left unchanged") }
}

/// Parses, pretty-prints, re-inserts the `--` comments, and checks the result re-parses to the same
/// AST and carries exactly the same comments in the same order.
// @sace-calls eq_ignoring_spans
// @sace-calls internal
// @sace-calls reinsert
// @sace-calls comment_texts
fn format_once(src: &str) -> Result<String, FmtError> {
    let module = parse_module(src).map_err(|e| FmtError { line: e.line, col: e.col, message: e.message })?;
    let mut code = pretty_print_module(&module);
    if !code.is_empty() && !code.ends_with('\n') {
        code.push('\n');
    }
    let out = comments::reinsert(src, &code).map_err(|e| internal(&e))?;
    let reparsed = parse_module(&out).map_err(|e| FmtError {
        line: e.line,
        col: e.col,
        message: format!("internal formatter error: output does not re-parse: {}", e.message),
    })?;
    if !module.eq_ignoring_spans(&reparsed) {
        return Err(internal("output changes the program AST"));
    }
    if comments::comment_texts(src).map_err(|e| internal(&e))? != comments::comment_texts(&out).map_err(|e| internal(&e))? {
        return Err(internal("output would lose, duplicate or reorder `--` comments"));
    }
    Ok(out)
}

/// Writes `contents` to a sibling temp file and renames it over `path`, keeping its permissions.
fn write_atomic(path: &Path, contents: &str) -> io::Result<()> {
    let name = path.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default();
    let tmp = path.with_file_name(format!(".{name}.sal-fmt-{}.tmp", std::process::id()));
    let perms = fs::metadata(path)?.permissions();
    let result = fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&tmp)
        .and_then(|mut file| {
            file.write_all(contents.as_bytes())?;
            file.sync_all()
        })
        .and_then(|()| fs::set_permissions(&tmp, perms))
        .and_then(|()| fs::rename(&tmp, path));
    if result.is_err() {
        let _ = fs::remove_file(&tmp);
    }
    result
}
