mod interp;
mod scan;
pub mod source_io;

pub use source_io::{MAX_SOURCE_BYTES, NOT_REGULAR_SOURCE, count_lines, read_regular_source, split_lines, strip_bom};

use crate::ast::Span;
use thiserror::Error;

/// One piece of an explicit `$"..."` interpolated string literal.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InterpPart {
    Literal(String),
    Expr(String, Span),
}

#[derive(Debug, Clone, PartialEq)]
pub enum TokenKind {
    // Keywords
    Unit,
    Record,
    Must,
    Choice,
    Interface,
    Function,
    Returns,
    Extern,
    Effects,
    NoneKw,
    Requires,
    Ensures,
    Do,
    End,
    Let,
    Mut,
    If,
    Else,
    Match,
    Case,
    While,
    Return,
    Read,
    Edit,
    Take,
    True,
    False,
    And,
    Or,
    Not,
    As,
    Old,
    Try,
    For,
    Break,
    Continue,

    // Literals & identifiers
    Ident(String),
    Int(u128),
    Float(f64, String),
    Str(String),
    InterpStr(Vec<InterpPart>),

    // Punctuation & operators
    FatArrow, // =>
    EqEq,     // ==
    NotEq,    // !=
    LtEq,     // <=
    GtEq,     // >=
    Eq,       // =
    Lt,       // <
    Gt,       // >
    Plus,     // +
    Minus,    // -
    Star,     // *
    Slash,    // /
    Percent,  // %
    LParen,   // (
    RParen,   // )
    LBracket, // [
    RBracket, // ]
    Comma,    // ,
    /// `;` — only inside `[...]` (the repeated array literal `[value; count]`).
    Semi,
    Colon, // :
    Dot,   // .
    DotDot,     // ..
    ColonColon, // ::
    Amp,        // &
    Pipe,       // |
    Caret,      // ^
    Tilde,      // ~
    Shl,        // <<
    Shr,        // >>
    Newline,
    Eof,
}

/// Generates [`TokenKind::spelling`] and the lexer lookup functions from one declarative
/// keyword/punctuation table so lexing and diagnostic spellings can never drift.
macro_rules! token_tables {
    (
        keywords { $($kw_var:ident => $kw_str:literal),* $(,)? }
        two_char { $($two_var:ident => ($two_str:literal, $two_bytes:literal)),* $(,)? }
        single_char { $($one_var:ident => ($one_str:literal, $one_ch:literal)),* $(,)? }
        context_single { $($ctx_var:ident => $ctx_str:literal),* $(,)? }
    ) => {
        impl TokenKind {
            /// The SAL spelling of a keyword or symbol token; `None` for literals, names and layout.
            #[must_use]
            pub const fn spelling(&self) -> Option<&'static str> {
                Some(match self {
                    $(Self::$kw_var => $kw_str,)*
                    $(Self::$two_var => $two_str,)*
                    $(Self::$one_var => $one_str,)*
                    $(Self::$ctx_var => $ctx_str,)*
                    Self::Ident(_)
                    | Self::Int(_)
                    | Self::Float(..)
                    | Self::Str(_)
                    | Self::InterpStr(_)
                    | Self::Newline
                    | Self::Eof => {
                        return None;
                    }
                })
            }

            pub(super) fn keyword_from_str(word: &str) -> Option<Self> {
                match word {
                    $($kw_str => Some(Self::$kw_var),)*
                    _ => None,
                }
            }

            pub(super) fn two_char_symbol(pair: &[u8]) -> Option<Self> {
                match pair {
                    $($two_bytes => Some(Self::$two_var),)*
                    _ => None,
                }
            }

            pub(super) fn plain_single_char(ch: char) -> Option<Self> {
                match ch {
                    $($one_ch => Some(Self::$one_var),)*
                    _ => None,
                }
            }
        }
    };
}

token_tables! {
    keywords {
        Unit => "unit", Record => "record", Must => "must", Choice => "choice",
        Interface => "interface", Function => "function", Returns => "returns", Extern => "extern",
        Effects => "effects", NoneKw => "none", Requires => "requires", Ensures => "ensures",
        Do => "do", End => "end", Let => "let", Mut => "mut", If => "if", Else => "else",
        Match => "match", Case => "case", While => "while", Return => "return", Read => "read",
        Edit => "edit", Take => "take", True => "true", False => "false", And => "and",
        Or => "or", Not => "not", As => "as", Old => "old", Try => "try", For => "for",
        Break => "break", Continue => "continue",
    }
    two_char {
        FatArrow => ("=>", b"=>"), EqEq => ("==", b"=="), NotEq => ("!=", b"!="),
        LtEq => ("<=", b"<="), GtEq => (">=", b">="), DotDot => ("..", b".."),
        ColonColon => ("::", b"::"), Shl => ("<<", b"<<"), Shr => (">>", b">>"),
    }
    single_char {
        Eq => ("=", '='), Lt => ("<", '<'), Gt => (">", '>'), Plus => ("+", '+'),
        Minus => ("-", '-'), Star => ("*", '*'), Slash => ("/", '/'), Percent => ("%", '%'),
        LParen => ("(", '('), RParen => (")", ')'), LBracket => ("[", '['), RBracket => ("]", ']'),
        Comma => (",", ','), Colon => (":", ':'), Dot => (".", '.'), Caret => ("^", '^'),
        Tilde => ("~", '~'),
    }
    context_single {
        Semi => ";", Amp => "&", Pipe => "|",
    }
}

/// How a parse diagnostic names a token (P2-18c): its SAL spelling (keyword `old`, `(`), never
/// the internal enum name (`Old`, `LParen`).
impl std::fmt::Display for TokenKind {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Ident(name) => write!(f, "identifier `{name}`"),
            Self::Int(n) => write!(f, "integer `{n}`"),
            Self::Float(_, raw) => write!(f, "number `{raw}`"),
            Self::Str(_) | Self::InterpStr(_) => f.write_str("a string literal"),
            Self::Newline => f.write_str("end of line"),
            Self::Eof => f.write_str("end of file"),
            other if other.spelling().is_some_and(|s| s.chars().all(|c| c.is_ascii_alphabetic())) => {
                write!(f, "keyword `{}`", other.spelling().unwrap_or_default())
            }
            other => write!(f, "`{}`", other.spelling().unwrap_or_default()),
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Error)]
#[error("lex error at {line}:{col}: {message}")]
pub struct LexError {
    pub line: u32,
    pub col: u32,
    pub message: String,
}

/// A `--` line comment: where it starts and its text from `--` up to (not including) the line end.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Comment {
    pub span: Span,
    pub text: String,
}

pub fn tokenize(src: &str) -> Result<Vec<Token>, LexError> {
    scan::scan_tokens(src, &mut Vec::new())
}

/// [`tokenize`] plus every `--` comment the lexer skipped, in source order (the trivia `sal fmt` keeps).
pub fn tokenize_with_comments(src: &str) -> Result<(Vec<Token>, Vec<Comment>), LexError> {
    let mut comments = Vec::new();
    let tokens = scan::scan_tokens(src, &mut comments)?;
    Ok((tokens, comments))
}
