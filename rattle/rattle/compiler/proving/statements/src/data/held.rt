// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A type's values are declared before the crate's specs, and a `Model` or an `Owns` may cite those. So the
//! declaration takes the values of each such type that it holds, after its own parameters.

use crate::Error;
use crate::data::{Data, built_in, declared_part, types_held};
use crate::names::{Library, Named, logic, part_name};
use crate::scope::{Arguments, Level, Value};
use crate::terms::{Selection, Terms};
use antt::Term;
use base::{ItemId, Name};
use std::collections::{BTreeMap, BTreeSet};
use types::{DataRef, ItemRef};

/// Those of its own crate, in the order of their paths.
pub fn described_in<'a>(ty: DataRef<'a>, described: &[ItemId]) -> Vec<ItemRef<'a>> {
    let (mut found, mut seen, mut pending) = (BTreeMap::new(), BTreeSet::new(), vec![ty]);
    while let Some(next) = pending.pop() {
        for other in types_held(next) {
            let item = other.item();
            if item.krate() != ty.item().krate() || built_in(item.lang()).is_some() {
                continue;
            }

            if described.contains(&item.id()) {
                found.insert(String::from(item.path().as_str()), item);
            } else if seen.insert(item.id()) {
                pending.push(other);
            }
        }
    }
    found.values().copied().collect()
}

/// Adds a parameter for each of those.
pub(super) fn bind_described(binders: &mut Named, held: &[ItemRef<'_>]) -> Result<(), Error> {
    for item in held {
        let parameters = Terms::new(*item)?.bind(Selection::Types, 0)?;
        binders.push(
            &part_name(item.path(), "Value"),
            parameters.into_pis(Term::Universe(0)),
        );
    }
    Ok(())
}

/// Inside such a declaration, the values of one of the crate's types, and what follows that type's arguments.
pub(crate) fn early_values(
    ty: DataRef<'_>,
    levels: &[Level],
    described: &[ItemId],
) -> (Term, Vec<Term>) {
    let (item, mut held) = (ty.item(), Vec::new());
    if let Some(name) = built_in(item.lang()) {
        return (logic(&format!("{name}-Value")), held);
    }
    if described.contains(&item.id()) {
        return (parameter_for(item), held);
    }

    for other in described_in(ty, described) {
        held.push(parameter_for(other));
    }
    let declared = Library::Values.cite(item, declared_part(item));
    (crate::at_levels(declared, levels), held)
}

impl<'w, 'a> Data<'w, 'a> {
    /// What the contracts pass for one of those parameters. It is at the levels that some field gives it.
    pub(super) fn values_of_held(&mut self, held: ItemRef<'a>) -> Result<Term, Error> {
        let values = Library::Contracts.cite(held.path(), "Value");
        if held.generics().levels().is_empty() {
            return Ok(values);
        }

        let (mut seen, mut pending) = (BTreeSet::new(), vec![(self.ty, self.terms.scope.own())]);
        while let Some((ty, at)) = pending.pop() {
            for part in self.held_by_fields(ty, &at)? {
                let Some(other) = part.as_data() else {
                    continue;
                };
                if other.id() == held.id() {
                    return Ok(crate::at_levels(values, &part.arguments().levels));
                }
                if other.item().krate() == held.krate() && seen.insert(other.id()) {
                    pending.push((other, part.arguments()));
                }
            }
        }
        Ok(values)
    }

    fn held_by_fields(
        &mut self,
        ty: DataRef<'a>,
        at: &Arguments<'a>,
    ) -> Result<Vec<Value<'a>>, Error> {
        let mut all = Vec::new();
        for (_, fields) in ty.variants() {
            for field in &fields {
                let value = self.terms.scope.evaluate(*field, at)?;
                all.append(&mut self.held_types(&value));
            }
        }
        Ok(all)
    }
}

fn parameter_for(item: ItemRef<'_>) -> Term {
    Term::Variable(Name::new(&part_name(item.path(), "Value")))
}
