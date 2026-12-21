// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An `async fn`'s clauses speak of its arguments and its output, and never of its future.

use crate::builder::Builder;
use crate::items::Callable;
use crate::terms::expr::Expr;
use crate::terms::text::Piece;
use crate::terms::text::Piece::{Atom, Fixed};

/// Whether it is a method of a function's future, and so has that function's text in its summary.
pub(super) fn is_opaque_method(function: Callable<'_>) -> bool {
    !function.signature().is_async() && statements::opaque_type_of(function.item()).is_some()
}

impl<'a> Builder<'a> {
    /// What the call of an `async fn` ensures. The last of the values is its future.
    pub(super) fn promise_pieces(
        &self,
        function: Callable<'a>,
        this_call: Expr<'a>,
        values: &[Expr<'a>],
    ) -> Option<Vec<Piece<'a>>> {
        let (future, arguments) = values.split_last()?;
        let mut pieces = vec![Fixed("{ promises : Promises "), Atom(*future)];
        let part = self.exprs.word("ensures");
        if let Some(mut clause) = self.written_pieces(function, part, this_call, arguments) {
            pieces.push(Fixed(" (λ result. "));
            pieces.append(&mut clause);
            pieces.push(Fixed(")"));
        }
        if function.declared.future()?.drops.is_some() {
            pieces.push(Fixed("; cancels : Cancels "));
            pieces.push(Atom(*future));
        }
        pieces.push(Fixed("; }"));
        Some(pieces)
    }
}
