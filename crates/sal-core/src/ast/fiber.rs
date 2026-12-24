//! `scope`, `spawn` and `select`: the structured-concurrency statements of SAL.
//!
//! All three are one node, because every pass that only walks a body treats them alike: each arm
//! evaluates its arguments, may bind one name, and runs a block. `scope` and `spawn` have exactly
//! one arm; `select` has one for each `case`.
//!
//! Stage 0 parses, prints, resolves and checks these statements, so that SACE can store them. It
//! never compiles them: monomorphization rejects a body that contains one, and `sal3` builds it.

use super::expr::CallArg;
use super::stmt::Stmt;
use super::types::Span;
use serde::{Deserialize, Serialize};

/// Which statement a [`FiberStmt`] is.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum FiberKind {
    /// `scope name do ... end`: waits for the fibers started in it.
    Scope,
    /// `spawn(edit scope, take value) do ... end`: starts a fiber.
    Spawn,
    /// `select case ... end`: runs the arm that is ready first.
    Select,
}

impl FiberKind {
    /// The word that starts the statement.
    #[must_use]
    pub fn word(self) -> &'static str {
        match self {
            Self::Scope => "scope",
            Self::Spawn => "spawn",
            Self::Select => "select",
        }
    }
}

/// What a [`FiberArm`] waits for before its body runs.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum FiberWait {
    /// The body of a `scope` or `spawn`, which waits for nothing.
    Nothing,
    /// `case recv(edit receiver) => name`
    Receive,
    /// `case send(edit sender, take value)`
    Send,
    /// `case after(milliseconds)`
    After,
    /// `case cancelled`
    Cancelled,
    /// `case closed`
    Closed,
}

impl FiberWait {
    /// Every wait of a `select` arm with its word and argument count.
    const ARMS: [(&'static str, Self, usize); 5] = [
        ("recv", Self::Receive, 1),
        ("send", Self::Send, 2),
        ("after", Self::After, 1),
        ("cancelled", Self::Cancelled, 0),
        ("closed", Self::Closed, 0),
    ];

    /// The wait that `word` names behind `case`.
    #[must_use]
    pub fn from_word(word: &str) -> Option<Self> {
        Self::ARMS.iter().find(|arm| arm.0 == word).map(|arm| arm.1)
    }

    /// The word behind `case`; empty for [`FiberWait::Nothing`].
    #[must_use]
    pub fn word(self) -> &'static str {
        Self::ARMS.iter().find(|arm| arm.1 == self).map_or("", |arm| arm.0)
    }

    /// How many arguments the arm takes.
    #[must_use]
    pub fn arity(self) -> usize {
        Self::ARMS.iter().find(|arm| arm.1 == self).map_or(0, |arm| arm.2)
    }
}

/// One block of a [`FiberStmt`].
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct FiberArm {
    pub wait: FiberWait,
    pub args: Vec<CallArg>,
    /// The name of a `scope`, or of the value that `recv` binds.
    pub binding: Option<String>,
    pub body: Vec<Stmt>,
    pub span: Span,
}

/// A `scope`, `spawn` or `select` statement.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct FiberStmt {
    pub kind: FiberKind,
    pub arms: Vec<FiberArm>,
    pub span: Span,
}
