// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a message needs besides its error: why a bound fails, and which names are ambiguous.

ghost { from Rattle.typeck.specs.Closed use CanSolve };
ghost { from Rattle.typeck.specs.Ids use error_needs };
ghost { from Rattle.types.specs.Closure.Closed use Knows };
ghost { from Rattle.types.specs.Known use IsItem };
ghost { from Rattle.types.specs.Ranges use count };
ghost { from Rattle.types.specs.Table use entries_needed };

use super::Names;
use crate::Error;
use base::{ItemId, Name};
use traits::{Impls, Solver};
use types::proved::Inference;
use types::{Head, Items, Sort, Ty};
use walk::{Preorder, Seen};

impl Error {
    /// Its message. The solver, the inference and `id` are those of the check, and `name` is the one that
    /// the error points at.
    pub fn explain(
        self,
        items: &Items,
        solver: &Solver<'_>,
        inference: &mut types::Inference,
        id: ItemId,
        name: &Option<Name>,
    ) -> String
        requires known {
            IsItem items.now id × CanSolve items.now solver.now.inner inference.old.inner
        }
        requires has { error_needs self ≤ count inference.old.inner.table }
        ensures solver { CanSolve items.now solver.now.inner inference.new.inner }
        ensures grows { count inference.old.inner.table ≤ count inference.new.inner.table }
    {
        let cause = match self.bound() {
            Some(bound) => solver.proved().cause(&mut inference.inner, bound),
            None => None,
        };

        let ((first, second), mut ids) = (self.types(), Vec::new());
        add_items(&inference.inner, first, &mut ids);
        add_items(&inference.inner, second, &mut ids);
        add_items(&inference.inner, cause, &mut ids);
        let namesakes = namesakes_among(items, &ids);

        let names = Names {
            items,
            inference: &inference.inner,
            id,
            namesakes: &namesakes,
        };
        self.message(names, name, cause)
    }

    fn bound(self) -> Option<Ty>
        ensures { entries_needed result ≤ error_needs self }
    {
        match self {
            Error::UnsatisfiedBound(bound) => Some(bound),
            Error::UnmetMethod { bound, .. } => Some(bound),
            _ => None,
        }
    }

    /// Those that a reader has to tell apart.
    fn types(self) -> (Option<Ty>, Option<Ty>) {
        match self {
            Error::MismatchedTypes { expected, found } => (Some(expected), Some(found)),
            Error::InvalidCast { from, to } => (Some(from), Some(to)),
            Error::UnmetMethod { receiver, .. } => (Some(receiver), None),
            Error::UnsatisfiedBound(bound) => (Some(bound), None),
            _ => (None, None),
        }
    }
}

/// The message for a type that a later pass finds to lack a trait with no arguments, in the item `id`.
pub fn unimplemented(
    items: &Items,
    impls: &Impls,
    inference: &mut types::Inference,
    id: ItemId,
    trait_id: ItemId,
    ty: Ty,
) -> Option<String>
    requires { Knows items.now inference.old.inner.table }
    ensures { Knows items.now inference.new.inner.table }
{
    if !items.is_closed()
        || items.find_known(id).is_none()
        || !items.has(trait_id, Sort::Trait)
        || has_arguments(items, trait_id)
        || !inference.inner.table().has(ty)
    {
        return None;
    }
    let bound = inference.inner.bound(items, trait_id, &[ty]);
    let solver = Solver::of_known(items, impls, inference, id);
    Some(Error::UnsatisfiedBound(bound).explain(items, &solver, inference, id, &None))
}

/// A type of the item `id`, as messages write it.
pub fn name_of_type(items: &Items, inference: &Inference, id: ItemId, ty: Ty) -> Option<String>
    requires { Knows items.now inference.now.table }
{
    if !items.is_closed() || items.find_known(id).is_none() || !inference.table().has(ty) {
        return None;
    }
    let names = Names {
        items,
        inference,
        id,
        namesakes: &[],
    };
    Some(names.of(ty))
}

/// Whether a trait has more parameters than `Self` and its own witness.
fn has_arguments(items: &Items, trait_id: ItemId) -> bool {
    matches!(items.find(trait_id), Some(item) if item.generics().parameters().len() > 2)
}

/// Adds the structs, enums and traits that a type names.
fn add_items(inference: &Inference, ty: Option<Ty>, ids: &mut Vec<ItemId>) {
    let Some(whole) = ty else {
        return;
    };
    let (mut walk, mut seen) = (Preorder::new(whole), Seen::new());
    while let Some(part) = walk.next()
        && inference.table().has(part)
    {
        if let Head::Named(id) | Head::Bound { trait_id: id, .. } = inference.head(part)
            && !ids.contains(&id)
        {
            ids.push(id);
        }
        if !matches!(
            inference.head(part),
            Head::Impl(_) | Head::BuiltIn(_) | Head::Closure(_) | Head::Part(_)
        ) && seen.is_new(inference.resolve(part))
        {
            walk.enter(inference.children(part));
        }
    }
}

fn namesakes_among(items: &Items, ids: &[ItemId]) -> Vec<ItemId> {
    let mut namesakes = Vec::new();
    for &id in ids {
        if has_namesake(items, id, ids) {
            namesakes.push(id);
        }
    }
    namesakes
}

fn has_namesake(items: &Items, id: ItemId, ids: &[ItemId]) -> bool {
    for &other in ids {
        if other != id
            && let (Some(this), Some(that)) = (items.find(id), items.find(other))
            && this.name() == that.name()
        {
            return true;
        }
    }
    false
}
