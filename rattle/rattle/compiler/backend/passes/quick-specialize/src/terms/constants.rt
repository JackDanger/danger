// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds where a witness keeps one of its trait's constants.

ghost {
  from Rattle.specializer.specs.Internal.Terms.Constants use
    IsArgument, IsBelow, IsHeld, IsScalarAt, LeadsTo
};
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from native.List use get_elem? as slice_get };

use super::{Kind, TermId, Terms, own};
use base::ItemId;
use mir::{Declaration, ImplConstant, List, TermIndex, Ty};

#[derive(Clone, Copy)]
pub(crate) struct Wanted {
    pub witness: TermId,
    pub trait_id: ItemId,
    pub index: u32,
}

#[derive(Clone, Copy)]
pub(crate) enum Held {
    Static(ItemId),
    /// A const argument.
    Number(u64),
}

#[derive(Clone, Copy)]
pub(crate) enum Place {
    Here(Held),
    /// In one of the witness's arguments.
    Further(Wanted),
}

/// `None` if the impl hasn't been lent, or lacks the constant.
#[never_panics]
pub(crate) fn find(terms: &Terms<'_>, first: Wanted) -> Option<Held>
    requires { first.witness < length terms.now.nodes }
    ensures { IfSome result (IsHeld terms.now first) }
{
    let mut wanted = first;
    'forwarding: loop {
        match look_up(terms, wanted)? {
            Place::Here(held) => return Some(held),
            Place::Further(next) => wanted = next,
        }
    }
}

#[never_panics]
fn look_up(terms: &Terms<'_>, wanted: Wanted) -> Option<Place>
    requires { wanted.witness < length terms.now.nodes }
    ensures leads { IfSome result (LeadsTo terms.now wanted) }
    ensures has { IfSome result (IsBelow (length terms.now.nodes)) }
{
    let node = terms.known(wanted.witness);
    let Kind::Impl = node.kind else {
        return None;
    };
    let item = terms.noted.library.item(terms.items.item(node.payload))?;
    let Declaration::Impl(found) = item.declaration() else {
        return None;
    };
    if found.trait_id.to_bits() != wanted.trait_id.to_bits() {
        return None;
    }

    let constant = nth(found.constants.clone(), wanted.index)?;
    match constant {
        ImplConstant::InStatic(id) => Some(Place::Here(Held::Static(id))),
        ImplConstant::ConstParameter(parameter) => {
            let term = argument(terms, wanted.witness, parameter)?;
            let Kind::Const = terms.known(term).kind else {
                return None;
            };
            Some(Place::Here(Held::Number(terms.number(term))))
        }
        ImplConstant::Forwarded(parameter, trait_id, index) => {
            let witness = argument(terms, wanted.witness, parameter)?;
            Some(Place::Further(Wanted {
                witness,
                trait_id,
                index,
            }))
        }
    }
}

#[never_panics]
fn nth(mut constants: List<'_, ImplConstant>, index: u32) -> Option<ImplConstant>
    ensures { IfSome result λ it. slice_get constants index ≡ Some it }
{
    let mut left = index;
    while let Some(constant) = constants.next() {
        if left == 0 {
            return Some(constant);
        }
        left -= 1;
    }
    None
}

#[never_panics]
pub(crate) fn argument(terms: &Terms<'_>, term: TermId, index: TermIndex) -> Option<TermId>
    requires { term < length terms.now.nodes }
    ensures is { IfSome result (IsArgument terms.now term index) }
    ensures has { IfSome result λ it. it < length terms.now.nodes }
{
    if index < terms.known(term).arguments.len {
        Some(terms.known_argument(term, index))
    } else {
        None
    }
}

/// Whether a type of the instance's function is this scalar at its arguments.
#[never_panics]
pub(crate) fn is_scalar_at(terms: &Terms<'_>, instance: TermId, ty: Ty, scalar: TermId) -> bool
    requires { instance < length terms.now.nodes }
    ensures { IsTrue result → IsScalarAt terms.now instance ty scalar }
{
    let Ty::Term(index) = ty else {
        return own::own_type(terms, ty) == scalar;
    };
    match argument(terms, instance, index) {
        Some(term) => term == scalar,
        None => false,
    }
}
