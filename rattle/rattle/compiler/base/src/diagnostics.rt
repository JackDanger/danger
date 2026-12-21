// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The errors that a pass finds.

ghost { from Rattle.base.specs.Span use Extent };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::Span;
use std::marker::Model;

/// The errors of one job, in the order that it reported them.
///
/// `E` is the pass's own enum of errors. Only `cli` turns them into text.
#[derive(Debug, Drop)]
#[must_use]
pub struct Diagnostics<E> {
    errors: Vec<(Span, E)>,
}

impl<E> Model for Diagnostics<E> {
    ghost Value = { List (Extent × E) };

    ghost Diagnostics = {
        λ errors. errors
    };
}

impl<E> Diagnostics<E> {
    pub fn new() -> Self
        ensures { result ≡ [] }
    {
        Diagnostics { errors: Vec::new() }
    }

    #[inline]
    pub fn is_empty(&self) -> bool
        ensures { IsTrue result ↔ (self.now ≡ []) }
    {
        self.errors.is_empty()
    }

    pub fn as_slice(&self) -> &[(Span, E)]
        ensures { result.now ≡ self.now }
    {
        self.errors.as_slice()
    }

    #[cold]
    pub fn report(&mut self, span: Span, error: E)
    where
        E: Drop,
        ensures { self.new ≡ self.old ++ (span, error) ∷ [] }
    {
        self.errors.push((span, error));
    }
}

impl<E: PartialEq> PartialEq for Diagnostics<E> {
    ghost { from Rattle.base.specs.Reports use same_span, span_laws };
    ghost { from Rattle.core.specs.Traits.Cmp use list_eq };
    ghost {
      from Rattle.core.specs.Lemmas.Traits.PartialCmp use
        both_equal, equal_on, list_equal, of_equivalence
    };

    ghost eq = { list_eq λ x y. same_span x y && E-PartialEq.eq x.1 y.1 };
    ghost laws = { list_equal (both_equal (of_equivalence (span_laws E)) (equal_on (λ (x : Extent × E). x.1) E-PartialEq.laws)) };

    fn eq(&self, other: &Self) -> bool {
        self.errors == other.errors
    }
}

impl<E: Eq> Eq for Diagnostics<E> {
    ghost { from Rattle.base.specs.Reports use span_laws };
    ghost { from Rattle.core.specs.Lemmas.Traits.Cmp use both_equal, equal_on, list_equal };

    ghost laws = { list_equal (both_equal (span_laws E) (equal_on (λ (x : Extent × E). x.1) E-Eq.laws)) };
}
