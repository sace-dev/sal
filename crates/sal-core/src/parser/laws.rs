//! `law` declarations: parsing and canonical rendering.
//!
//! ```text
//! law name(a: T, b: U)
//!   requires <Bool expr>          -- any number, in any order with `let` / `ensures`
//!   let x [: T] = <expr>
//!   ensures <Bool expr>           -- at least one
//!   proof auto | lean <Name> | tested
//! end
//! ```
//!
//! `law`, `proof`, `auto`, `lean` and `tested` are contextual words, not keywords.

use super::pretty::{format_params, render_expr, render_type};
use super::{ParseError, Parser};
use crate::ast::{LawClause, LawDecl, LawProof};
use crate::lexer::TokenKind;
use std::fmt::Write as _;

impl Parser {
    // @sace-calls parse_law_clause
    // @sace-calls parse_law_proof
    /// `law name(params) clauses [proof ...] end` (the current token is the word `law`).
    pub(super) fn parse_law(&mut self) -> Result<LawDecl, ParseError> {
        let span = self.advance().span;
        let (name, _) = self.expect_ident("law name")?;
        let params = self.parse_params()?;
        let mut clauses = Vec::new();
        let mut proof = LawProof::Auto;
        loop {
            self.skip_newlines();
            match self.peek_kind() {
                TokenKind::Requires | TokenKind::Ensures | TokenKind::Let => clauses.push(self.parse_law_clause()?),
                TokenKind::Ident(word) if word == "proof" => {
                    proof = self.parse_law_proof()?;
                    self.skip_newlines();
                    break;
                }
                _ => break,
            }
        }
        if !clauses.iter().any(|c| matches!(c, LawClause::Ensures(..))) {
            return self.err(format!("law `{name}` needs at least one `ensures` clause"));
        }
        self.consume(&TokenKind::End, "`end` closing the law")?;
        Ok(LawDecl { name, params, clauses, proof, namespace: Vec::new(), span })
    }

    /// One `requires e`, `ensures e`, or `let x [: T] = e` clause.
    fn parse_law_clause(&mut self) -> Result<LawClause, ParseError> {
        let kind = self.peek_kind().clone();
        let span = self.advance().span;
        Ok(match kind {
            TokenKind::Requires => LawClause::Requires(self.parse_expr()?, span),
            TokenKind::Ensures => LawClause::Ensures(self.parse_expr()?, span),
            _ => {
                let (name, _) = self.expect_ident("law `let` name")?;
                let ty = if matches!(self.peek_kind(), TokenKind::Colon) {
                    self.advance();
                    Some(self.parse_type()?)
                } else {
                    None
                };
                self.consume(&TokenKind::Eq, "`=`")?;
                LawClause::Let { name, ty, value: self.parse_expr()?, span }
            }
        })
    }

    /// `proof auto`, `proof tested`, or `proof lean A.B.name`.
    fn parse_law_proof(&mut self) -> Result<LawProof, ParseError> {
        self.advance();
        let (how, _) = self.expect_ident("`auto`, `lean <Name>` or `tested` after `proof`")?;
        match how.as_str() {
            "auto" => Ok(LawProof::Auto),
            "tested" => Ok(LawProof::Tested),
            "lean" => {
                let (mut path, _) = self.expect_ident("Lean theorem name after `proof lean`")?;
                while matches!(self.peek_kind(), TokenKind::Dot) {
                    self.advance();
                    let (seg, _) = self.expect_ident("Lean name segment after `.`")?;
                    path.push('.');
                    path.push_str(&seg);
                }
                Ok(LawProof::Lean(path))
            }
            other => self.err(format!("unknown proof mode `{other}`: expected `auto`, `lean <Name>` or `tested`")),
        }
    }
}

// @sace-calls format_params
// @sace-calls render_type
/// Canonical text of `law` (re-parses to the same declaration; `proof auto` is implicit). A
/// multi-line `if` / `match` continues at its clause's indentation.
pub(super) fn render_law(law: &LawDecl) -> String {
    let mut out = format!("law {}({})\n", law.name, format_params(&law.params));
    let render_expr = |e: &crate::ast::Expr| render_expr(e).replace('\n', "\n  ");
    for clause in &law.clauses {
        let _ = match clause {
            LawClause::Requires(e, _) => writeln!(out, "  requires {}", render_expr(e)),
            LawClause::Ensures(e, _) => writeln!(out, "  ensures {}", render_expr(e)),
            LawClause::Let { name, ty: Some(t), value, .. } => {
                writeln!(out, "  let {name}: {} = {}", render_type(t, false), render_expr(value))
            }
            LawClause::Let { name, ty: None, value, .. } => writeln!(out, "  let {name} = {}", render_expr(value)),
        };
    }
    match &law.proof {
        LawProof::Auto => {}
        LawProof::Lean(name) => {
            let _ = writeln!(out, "  proof lean {name}");
        }
        LawProof::Tested => out.push_str("  proof tested\n"),
    }
    out.push_str("end\n");
    out
}
