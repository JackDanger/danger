// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A crate's `types` has each variant under its bare name, which a constant or a static may have too.

use crate::headers::Headers;
use antt::{Fields, Module, Signature, Term};
use statements::{Library, name_of};
use std::collections::BTreeSet;
use types::{Item, ItemKind, Owner};

const OVERLOAD: &str = "-Overload";

#[never_panics]
pub(super) fn variants_in(headers: &Headers) -> BTreeSet<String> {
    let mut names = BTreeSet::new();
    for id in headers.locations.keys() {
        if let Some(item) = headers.definitions.items().find(*id)
            && let ItemKind::Type(it) = item.kind()
            && it.is_enum()
        {
            for variant in it.variants() {
                names.insert(String::from(variant.name()));
            }
        }
    }
    names
}

/// A constant's name in `types` is its path, or `E-Constant` if that is a variant's name.
#[never_panics]
pub(super) fn constant_name(constant: &Item, variants: &BTreeSet<String>) -> String {
    let mut name = name_of(constant.path());
    if variants.contains(&name) {
        name.push_str("-Constant");
    }
    name
}

/// Declares a second constructor of each such name. antt then takes the name for the variant only where it expects
/// that enum, so `types.E ≡ 2` is an error even if the enum is shaped like the numbers.
#[never_panics]
pub(super) fn overload_shared_names(headers: &Headers, types: &mut Module) {
    let (mut variants, module) = (
        variants_in(headers),
        Library::Values.path(headers.definitions.krate()),
    );
    types.set_signature(Signature::empty());
    for (id, location) in &headers.locations {
        if let Some(item) = headers.definitions.items().find(*id)
            && is_value_of_module(item)
            && variants.remove(&String::from(item.name()))
        {
            let name = format!("{}{OVERLOAD}", item.name());
            let only = Fields::cons(item.name(), Term::global(&module, &name), Fields::Empty);
            types.define(
                &name,
                Term::Universe(0),
                Term::Data(Box::new(only)),
                Some(*location),
            );
        }
    }
    types.set_signature(Signature::plain());
}

/// Whether it is a constant or a static of a module, and not of an impl, a trait or a body.
#[never_panics]
fn is_value_of_module(item: &Item) -> bool {
    let is_free = matches!(item.constant(), Some((Owner::Module, _)))
        || matches!(item.kind(), ItemKind::Static(_));
    is_free && !item.path().is_in_block()
}

/// Adds to an error of antt's that mentions the second constructor, which may be another crate's.
#[never_panics]
pub(super) fn advice_on_shared_name(message: &str) -> Option<String> {
    let (before, _) = message.split_once(OVERLOAD)?;
    let name = before.rsplit(|it: char| it == '`' || it == '.').next()?;
    Some(format!(
        "{message}\n`{name}` is both a variant and a constant; a scalar constant is `{name}-Constant`, or `m-{name}` in a module `m`"
    ))
}
