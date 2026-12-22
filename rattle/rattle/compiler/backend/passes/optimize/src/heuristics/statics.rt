// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The statics and functions that are yet to be looked into.

ghost { from Rattle.mir_optimizer.specs.Terms use AreBelow, count_of };

use crate::terms::{Head, TermId, Terms};
use base::ItemId;
use mir::{Constant, GenericArg, List, Term, TermIndex};
use std::collections::HashSet;

#[derive(Drop)]
pub struct Pending {
    pending: Vec<ItemId>,
    seen: HashSet<ItemId>,
}

impl Pending {
    pub fn new() -> Self {
        Pending {
            pending: Vec::new(),
            seen: HashSet::new(),
        }
    }

    pub fn note(&mut self, id: ItemId) {
        if self.seen.insert(id) {
            self.pending.push(id);
        }
    }

    pub fn next(&mut self) -> Option<ItemId> {
        self.pending.pop()
    }
}

pub fn all_known(indices: List<'_, TermIndex>) -> Vec<GenericArg> {
    let mut all = Vec::new();
    for index in indices {
        all.push(GenericArg::Known(index));
    }
    all
}

/// Such as a string, which may be long and points nowhere.
pub fn is_bytes(constant: &Constant<'_>) -> bool {
    matches!(constant, Constant::Aggregate(_, _, fields) if fields.as_bytes().is_some())
}

pub fn note_impls(terms: List<'_, Term<'_>>, impls: &mut Pending) {
    for term in terms {
        if let Term::Impl(id, _) = term {
            impls.note(id);
        }
    }
}

/// Notes the impls among the arguments, at any depth.
pub fn note_witnesses(
    terms: &Terms<'_>,
    arguments: &[TermId],
    seen: &mut HashSet<TermId>,
    impls: &mut Pending,
)
    requires { AreBelow (count_of terms.now) arguments.now }
{
    let mut left = arguments.to_vec();
    while let Some(term) = left.pop() {
        if !seen.insert(term) {
            continue;
        }
        if let Head::Applied(id) = terms.head(term) {
            impls.note(id);
        }
        left.extend_from_slice(terms.arguments(term));
    }
}
