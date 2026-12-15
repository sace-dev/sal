mod scan;
pub mod source_io;

pub use source_io::{MAX_SOURCE_BYTES, NOT_REGULAR_SOURCE, count_lines, read_regular_source, split_lines, strip_bom};

use crate::ast::Span;
use thiserror::Error;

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
    Colon,    // :
    Dot,      // .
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

impl TokenKind {
    /// The SAL spelling of a keyword or symbol token; `None` for literals, names and layout.
    #[must_use]
    pub const fn spelling(&self) -> Option<&'static str> {
        Some(match self {
            Self::Unit => "unit", Self::Record => "record", Self::Must => "must", Self::Choice => "choice",
            Self::Interface => "interface", Self::Function => "function", Self::Returns => "returns",
            Self::Extern => "extern", Self::Effects => "effects", Self::NoneKw => "none", Self::Requires => "requires",
            Self::Ensures => "ensures", Self::Do => "do", Self::End => "end", Self::Let => "let", Self::Mut => "mut",
            Self::If => "if", Self::Else => "else", Self::Match => "match", Self::Case => "case", Self::While => "while",
            Self::Return => "return", Self::Read => "read", Self::Edit => "edit", Self::Take => "take",
            Self::True => "true", Self::False => "false", Self::And => "and", Self::Or => "or", Self::Not => "not",
            Self::As => "as", Self::Old => "old", Self::Try => "try", Self::For => "for", Self::Break => "break",
            Self::Continue => "continue", Self::FatArrow => "=>", Self::EqEq => "==", Self::NotEq => "!=",
            Self::LtEq => "<=", Self::GtEq => ">=", Self::Eq => "=", Self::Lt => "<", Self::Gt => ">", Self::Plus => "+",
            Self::Minus => "-", Self::Star => "*", Self::Slash => "/", Self::Percent => "%", Self::LParen => "(",
            Self::RParen => ")", Self::LBracket => "[", Self::RBracket => "]", Self::Comma => ",", Self::Semi => ";",
            Self::Colon => ":", Self::Dot => ".", Self::DotDot => "..", Self::ColonColon => "::", Self::Amp => "&",
            Self::Pipe => "|", Self::Caret => "^", Self::Tilde => "~", Self::Shl => "<<", Self::Shr => ">>",
            Self::Ident(_) | Self::Int(_) | Self::Float(..) | Self::Str(_) | Self::Newline | Self::Eof => return None,
        })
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
            Self::Str(_) => f.write_str("a string literal"),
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
