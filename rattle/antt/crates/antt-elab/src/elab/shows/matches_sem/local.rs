// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The cases of a local `elim`, as text.

use crate::ast::{self, TmRef};
use crate::elab::shows::Elab;
use crate::span::Span;

/// What the numbers in a local form's text stand for.
pub(super) struct Cases {
    /// for each case, by its `ClauseId`: its body, and its span
    bodies: Vec<(TmRef, Span)>,
    /// for each case: `c p̄`, as one constructor's pattern. For a refusal's words and place alone ([`Cases::written`]).
    patterns: Vec<ast::Pat>,
    /// Whether a motive is written: then each case is a match of its own, whose columns are the constructor's fields and dimensions (12.1). For the same.
    pub(super) with_a_motive: bool,
}

impl Cases {
    /// What each case writes: its pattern, its body, and its span.
    pub(super) fn written(&self) -> impl Iterator<Item = (&ast::Pat, TmRef, Span)> {
        (self.patterns.iter().zip(&self.bodies)).map(|(p, (body, whole))| (p, *body, *whole))
    }
}

/// The cases as clauses of one explicit pattern, the case's constructor pattern (12.5); for each the tokens of the names that it binds; and the table that leads back.
pub(super) fn cases_as_told(el: &Elab<'_>, node: TmRef) -> Cases {
    let ast::Tm::Elim { motives, cases, .. } = el.ast.get(node) else {
        unreachable!("an elim")
    };
    let whole = |case: &ast::Case| (case.body, case.con_span.join(el.span(case.body)));
    Cases {
        bodies: cases.iter().map(whole).collect(),
        patterns: cases.iter().map(ast::Case::pattern).collect(),
        with_a_motive: !motives.is_empty(),
    }
}
