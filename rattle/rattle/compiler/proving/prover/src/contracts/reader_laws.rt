// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What other crates may know of a hidden reader, if its crate's `specs/` exports `X-map_values`.
//!
//! `X-read_maps` says that reading a value is reading it with its parameters' models, and then mapping over
//! those. It is a hidden part, as an `agrees` is: `proofs/` has its proof, and the verdict supplies that.

use super::Contracts;
use crate::constants::scalars::words_in;
use crate::hiding::Private;
use antt::{File, Module, Term};
use base::Name;
use statements::{Law, LawKind, Library, Named, Stated, apply_all, logic, part_name};
use std::collections::BTreeMap;
use types::{ClosedItems, DataRef, KindRef};

/// A theorem step that is given its crate's contracts lacks `specs`, so it goes by those.
#[never_panics]
pub(crate) fn state(
    items: ClosedItems<'_>,
    specs: &[File],
    known: &[Contracts],
    stated: &mut Stated,
    private: &mut Private,
) {
    let (words, mut by_reader) = (words_in(specs), BTreeMap::new());
    for id in &private.types {
        if let Some(item) = items.find(*id)
            && let KindRef::Type(ty) = &item.kind()
            && item.get().generics().levels().is_empty()
            && (words.contains(&part_name(item.path(), "map_values")) || has_law(known, *ty))
        {
            by_reader.insert(Name::new(&part_name(item.path(), "read")), *ty);
        }
    }
    if by_reader.is_empty() {
        return;
    }

    for definition in stated.contracts.take_definitions() {
        let (ty, signature) = (
            by_reader.get(&definition.name),
            definition.signature.clone(),
        );
        let location = definition.location;
        stated.contracts.add(definition);

        if let (Some(ty), Some(location)) = (ty, location) {
            let law = Law {
                subject: ty.id(),
                name: law_name(*ty),
                kind: LawKind::Agrees,
                location,
            };
            stated.contracts.set_signature(signature);
            define(*ty, &law, &mut stated.contracts);
            private.parts.push(law.name.clone());
            private.laws.push(law.name.clone());
            stated.laws.push(law);
        }
    }
}

/// The hidden reader that a part is the law of.
#[never_panics]
pub(crate) fn reader_of(part: &str) -> Option<&str> {
    part.strip_suffix("_maps")
}

#[never_panics]
fn law_name(ty: DataRef<'_>) -> Name {
    Name::new(&part_name(ty.item().path(), "read_maps"))
}

#[never_panics]
fn has_law(known: &[Contracts], ty: DataRef<'_>) -> bool {
    for it in known {
        if it.krate() == ty.item().krate() {
            return it.hidden_parts.as_slice().contains(&law_name(ty));
        }
    }
    false
}

/// The claim, a record of its proof, and the law as the field of an instance.
#[never_panics]
fn define(ty: DataRef<'_>, law: &Law, contracts: &mut Module) {
    let (path, name, location) = (ty.item().path(), law.name.as_str(), Some(law.location));
    let claim = Library::Contracts.cite(path, "read_maps-Type");
    let only_field = Named::new().with("it", claim).into_fields();
    let instance = quote::cite("RattleGenerated", "Terms", "the_instance").apply(
        Library::Contracts.cite(path, "read_maps-Hidden"),
    );

    contracts.define(
        &format!("{name}-Type"),
        Term::Universe(1),
        claim_of(ty),
        location,
    );
    contracts.define(
        &format!("{name}-Hidden"),
        Term::Universe(1),
        Term::Declared(Box::new(only_field)),
        location,
    );
    contracts.define(
        name,
        Library::Contracts.cite(path, "read_maps-Type"),
        Term::project(instance, "it"),
        location,
    );
}

/// `(D) (T ..) (ends) (T-read ..) (model) → X-read .. model ≡ X-map_values T-read .. (X-read .. read_code .. model)`
#[never_panics]
fn claim_of(ty: DataRef<'_>) -> Term {
    let (path, parameters) = (ty.item().path(), statements::type_parameters(ty));
    let mut binders = Named::new().with("declarations", logic("Declarations"));
    let (mut of_values, mut of_models) = (vec![Term::Local(0)], vec![Term::Local(0)]);
    for (name, _) in &parameters {
        of_values.push(Term::Local(binders.len()));
        of_models.push(logic("CodeValue"));
        binders.push(name.as_str(), Term::Universe(0));
    }
    of_values.push(Term::Local(binders.len()));
    of_models.push(Term::Local(binders.len()));
    binders.push("ends", logic("Ends"));

    let (mut map, mut parameter) = (Library::Specs.cite(path, "map_values"), 0usize);
    for (name, _) in &parameters {
        parameter = parameter.saturating_add(1);
        map = map.apply(Term::Local(binders.len()));
        of_values.push(Term::Local(binders.len()));
        of_models.push(logic("read_code"));
        let reader = logic("Reader").apply(Term::Local(parameter));
        binders.push(&format!("{name}-read"), reader);
    }

    let are_equal = quote::cite("std", "Path", "◌≡◌")
        .apply(read(ty, of_values, binders.len()))
        .apply(map.apply(read(ty, of_models, binders.len())));
    binders
        .with("model", logic("CodeValue"))
        .into_pis(are_equal)
}

#[never_panics]
fn read(ty: DataRef<'_>, arguments: Vec<Term>, model: usize) -> Term {
    let reader = Library::Contracts.cite(ty.item(), "read");
    apply_all(reader, arguments).apply(Term::Local(model))
}
