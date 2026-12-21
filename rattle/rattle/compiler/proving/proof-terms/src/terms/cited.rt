// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The contracts' clauses that goals cite.

use crate::builder::Builder;
use crate::items::Callable;
use crate::terms::expr::{Expr, Word};
use crate::terms::rows::{Key, Rows, mix};

/// One at its generics, with its function and its part's name.
#[derive(Clone, Copy)]
struct Clause<'a> {
    expr: u32,
    function: Callable<'a>,
    part: Word<'a>,
}

impl<'a> Key<Clause<'a>> for Expr<'a> {
    fn hash(&self) -> u64 {
        mix(0, self.number as u64)
    }

    fn is_of(&self, row: &Clause<'a>) -> bool {
        self.number == row.expr
    }
}

#[derive(Drop)]
pub(crate) struct Cited<'a>(Rows<Clause<'a>>);

impl<'a> Cited<'a> {
    pub(crate) fn new() -> Self {
        Cited(Rows::new())
    }
}

impl<'a> Builder<'a> {
    pub(crate) fn note_clause(&self, clause: Expr<'a>, function: Callable<'a>, part: &str) {
        let row = Clause {
            expr: clause.number,
            function,
            part: self.exprs.word(part),
        };
        self.cited.0.add(&clause, row);
    }

    pub(crate) fn clause_at(&self, expr: Expr<'a>) -> Option<(Callable<'a>, Word<'a>)> {
        let clause = self.cited.0.find(&expr)?;
        Some((clause.function, clause.part))
    }
}
