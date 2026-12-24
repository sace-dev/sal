//! `scope`, `spawn` and `select`. Their words stay ordinary names everywhere else: each statement
//! starts only where a statement that uses the name could not go on.

use super::{ParseError, Parser};
use crate::ast::{FiberArm, FiberKind, FiberStmt, FiberWait, Stmt};
use crate::lexer::TokenKind;

impl Parser {
    fn kind_ahead(&self, distance: usize) -> &TokenKind {
        self.tokens.get(self.pos + distance).map_or(&TokenKind::Eof, |token| &token.kind)
    }

    /// `spawn(..) do`: the `do` behind the closing bracket tells it from a call.
    fn at_spawn(&self) -> bool {
        if *self.kind_ahead(1) != TokenKind::LParen {
            return false;
        }
        let (mut open, mut distance) = (1_usize, 1_usize);
        while open > 0 {
            distance += 1;
            match self.kind_ahead(distance) {
                TokenKind::Eof => return false,
                TokenKind::LParen => open += 1,
                TokenKind::RParen => open -= 1,
                _ => {}
            }
        }
        *self.kind_ahead(distance + 1) == TokenKind::Do
    }

    /// `select` with an arm on a later line: `case` and one of the words of [`FiberWait`].
    fn at_select(&self) -> bool {
        let mut distance = 1;
        while *self.kind_ahead(distance) == TokenKind::Newline {
            distance += 1;
        }
        *self.kind_ahead(distance) == TokenKind::Case
            && matches!(self.kind_ahead(distance + 1), TokenKind::Ident(word) if FiberWait::from_word(word).is_some())
    }

    /// The concurrency statement that starts at the current token, if one does.
    // @sace-calls at_spawn
    // @sace-calls at_select
    pub(super) fn fiber_ahead(&self) -> Option<FiberKind> {
        let TokenKind::Ident(word) = self.peek_kind() else { return None };
        match word.as_str() {
            "scope" if matches!(self.kind_ahead(1), TokenKind::Ident(_)) && *self.kind_ahead(2) == TokenKind::Do => {
                Some(FiberKind::Scope)
            }
            "spawn" if self.at_spawn() => Some(FiberKind::Spawn),
            "select" if self.at_select() => Some(FiberKind::Select),
            _ => None,
        }
    }

    // @sace-calls parse_select_arm
    pub(super) fn parse_fiber(&mut self, kind: FiberKind) -> Result<Stmt, ParseError> {
        let span = self.advance().span;
        let arms = match kind {
            FiberKind::Scope => {
                let binding = Some(self.expect_ident("scope name")?.0);
                self.consume(&TokenKind::Do, "`do`")?;
                let body = self.parse_block(&[TokenKind::End])?;
                vec![FiberArm { wait: FiberWait::Nothing, args: Vec::new(), binding, body, span }]
            }
            FiberKind::Spawn => {
                let args = self.parse_args()?;
                self.consume(&TokenKind::Do, "`do`")?;
                let body = self.parse_block(&[TokenKind::End])?;
                vec![FiberArm { wait: FiberWait::Nothing, args, binding: None, body, span }]
            }
            FiberKind::Select => {
                let mut arms = Vec::new();
                self.skip_newlines();
                while !matches!(self.peek_kind(), TokenKind::End | TokenKind::Eof) {
                    arms.push(self.parse_select_arm()?);
                    self.skip_newlines();
                }
                arms
            }
        };
        self.consume(&TokenKind::End, "`end`")?;
        Ok(Stmt::Fiber(FiberStmt { kind, arms, span }))
    }

    /// `case recv(edit receiver) => name`, `case send(edit sender, take value)`, `case after(limit)`,
    /// `case cancelled` or `case closed`, and the block behind it. The checker counts the arguments.
    fn parse_select_arm(&mut self) -> Result<FiberArm, ParseError> {
        let span = self.consume(&TokenKind::Case, "`case` in `select`")?;
        let wait = match self.peek_kind() {
            TokenKind::Ident(word) => FiberWait::from_word(word),
            _ => None,
        };
        let Some(wait) = wait else {
            return self.err(format!(
                "expected `recv`, `send`, `after`, `cancelled` or `closed`, found {}",
                self.peek_kind()
            ));
        };
        self.advance();
        let args = if wait.arity() > 0 { self.parse_args()? } else { Vec::new() };
        let binding = if wait == FiberWait::Receive && *self.peek_kind() == TokenKind::FatArrow {
            self.advance();
            Some(self.expect_ident("name for the received value")?.0)
        } else {
            None
        };
        if !matches!(self.peek_kind(), TokenKind::Newline | TokenKind::Case | TokenKind::End | TokenKind::Eof) {
            return self.err(format!("expected end of line behind the arm, found {}", self.peek_kind()));
        }
        let body = self.parse_block(&[TokenKind::Case, TokenKind::End])?;
        Ok(FiberArm { wait, args, binding, body, span })
    }
}
