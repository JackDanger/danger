// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which of a trait's parts are its [inner bounds](types::Trait::inner_bounds).

ghost { from Rattle.resolve.specs.Scopes use Stays };
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Quantifiers use All };

use crate::scope::{Scope, Subject};
use crate::terms::TraitBound;
use base::{ItemId, checked};
use types::proved::Inference;
use types::{Head, Ty};

impl<'a> Scope<'a> {
    /// Notes where the bound that was just assumed is written.
    pub(crate) fn note_place(&mut self, subject: Subject<'a>)
        ensures { Stays self.old self.new }
    {
        if self.in_where_clause.len() < self.open_bounds.len() {
            self.in_where_clause
                .push(matches!(subject, Subject::Written(..)));
        }
    }

    /// `bounds` are the trait's parts from `first` on. Those before are `Self` and its associated types.
    pub(crate) fn inner_bounds(
        &self,
        types: &Inference,
        first: usize,
        bounds: &[TraitBound],
    ) -> Vec<u32>
        requires { All (λ it. Has types.now.table it.ty) bounds.now }
    {
        let (mut outer, mut inner) = (Vec::new(), Vec::new());
        for position in 0..bounds.len() {
            let index = checked::to_u32(first.saturating_add(position));
            let subject = types.child(bounds[position].ty, 0);
            match source_of(types, subject) {
                Some(source) if (source as usize) < first => outer.push(index),
                _ if self.is_left_to_users(position, bounds[position].trait_id) => {}
                Some(source) if outer.contains(&source) || inner.contains(&source) => {
                    inner.push(index);
                }
                // This is the hidden trait for a generic associated type's bounds.
                None if matches!(types.head(subject), Head::Part(_)) => outer.push(index),
                _ => {}
            }
        }
        inner
    }

    /// Users repeat a `where` clause, and the dialect gives them their own implicit `Drop` bounds.
    fn is_left_to_users(&self, position: usize, trait_id: ItemId) -> bool {
        match self.in_where_clause.get(position) {
            Some(&is_clause) => is_clause,
            None => self.implicit_drop() == Some(trait_id),
        }
    }
}

/// The part of the open trait that a type is, or is taken from. `Self` is part 0.
fn source_of(types: &Inference, ty: Ty) -> Option<u32>
    requires { Has types.now.table ty }
{
    let (mut whole, mut source) = (ty, None);
    while let Head::Part(index) = types.head(whole) {
        (whole, source) = (types.child(whole, 0), Some(index));
    }
    match types.head(whole) {
        Head::Parameter(0) => Some(0),
        Head::Parameter(_) => source,
        _ => None,
    }
}
