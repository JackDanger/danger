// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `Types`' methods, with a test that each handle is the table's own.

use base::ItemId;
use layout::{Concrete, Environment, Error, Layout, Types};
use mir::Generics;

pub fn instantiate(
    types: &mut Types<'_>,
    generics: &Generics<'_>,
    arguments: &[Concrete],
) -> Result<Environment, Error> {
    if !types.owns_all(arguments) {
        return Err(Error::Open);
    }
    types.instantiate(generics, arguments)
}

pub fn part(types: &mut Types<'_>, witness: Concrete, index: u32) -> Result<Concrete, Error> {
    if !types.owns(witness) {
        return Err(Error::Open);
    }
    types.part(witness, index)
}

pub fn method(
    types: &mut Types<'_>,
    witness: Concrete,
    trait_id: ItemId,
    index: u32,
) -> Result<(ItemId, Vec<Concrete>), Error> {
    if !types.owns(witness) {
        return Err(Error::Open);
    }
    types.method(witness, trait_id, index)
}

pub fn layout(types: &mut Types<'_>, ty: Concrete) -> Result<Layout, Error> {
    if !types.owns(ty) {
        return Err(Error::Open);
    }
    types.layout(ty)
}
