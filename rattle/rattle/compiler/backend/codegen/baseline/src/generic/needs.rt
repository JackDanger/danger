// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which layouts a function needs as it starts.

ghost { from Rattle.mir.specs.Meaning use ty_of };
ghost {
  from Rattle.x64_backend.specs.Frames.Tables use
    Each, IsLocalType, IsRequiredIfOpen, Suit, has_generic, is_generic
};
ghost { from Rattle.x64_backend.specs.Frames.Terms use is_listed };
ghost { from Rattle.x64_refinement.specs.Internal.Layouts use shapes_of };
ghost { from std.List use map };

use crate::frame::fits_frame;
use crate::refusal::Refusal;
use base::{ItemId, ItemIndex};
use layout::Layouts;
use limits::MAX_UNINDEXED_TERMS;
use mir::{Function, List, TermIndex, Ty};
use recipes::Slots;

/// Asks for the types of the open locals and of the result, which a thunk reads too.
pub fn request_locals(
    function: &Function<'_>,
    layouts: &Layouts<'_>,
    slots: &mut Slots,
) -> Result<(), Refusal> {
    request(function.result, layouts, slots)?;
    request_each(function.parameters.clone(), layouts, slots)?;
    request_each(function.variables.clone(), layouts, slots)
}

fn request_each(
    types: List<'_, Ty>,
    layouts: &Layouts<'_>,
    slots: &mut Slots,
) -> Result<(), Refusal> {
    for ty in types {
        request(ty, layouts, slots)?;
    }
    Ok(())
}

fn request(ty: Ty, layouts: &Layouts<'_>, slots: &mut Slots) -> Result<(), Refusal> {
    if let Ty::Term(term) = ty
        && !fits_frame(term, layouts)
    {
        slots.local(term)?;
    }
    Ok(())
}

/// Whether the runtime starts the function just when MIR can. The slots may be another backend's.
pub fn suit(function: &Function<'_>, layouts: &Layouts<'_>, slots: &Slots) -> bool
    ensures { result ≡ true → Suit function.now layouts.now slots.now }
{
    let is_plain = function.generics.parameter_count == 0;
    let has_order = slots.is_plain() == is_plain;
    let has_values = !is_plain | layouts.terms_have_values();

    let returned = is_required(function.result, layouts, slots);
    let parameters = are_required(function.parameters.clone(), layouts, slots);
    let variables = are_required(function.variables.clone(), layouts, slots);
    let only_locals = are_locals(function, slots.required());

    has_order & has_values & returned & parameters & variables & only_locals
}

fn are_required(mut types: List<'_, Ty>, layouts: &Layouts<'_>, slots: &Slots) -> bool
    ensures {
        result ≡ true
        → Each (IsRequiredIfOpen (shapes_of layouts.now) slots.now) (map ty_of types)
    }
{
    while let Some(ty) = types.next() {
        if !is_required(ty, layouts, slots) {
            return false;
        }
    }
    true
}

fn is_required(ty: Ty, layouts: &Layouts<'_>, slots: &Slots) -> bool
    ensures { result ≡ true → IsRequiredIfOpen (shapes_of layouts.now) slots.now (ty_of ty) }
{
    match ty {
        Ty::Term(term) => fits_frame(term, layouts) || slots.is_required(term),
        _ => true,
    }
}

fn are_locals(function: &Function<'_>, terms: &[TermIndex]) -> bool
    ensures { result ≡ true → Each (IsLocalType function.now) terms.now }
{
    if terms.len() <= MAX_UNINDEXED_TERMS {
        return are_found(function, List::new(terms));
    }

    let mut locals = ItemIndex::new();
    list_terms(&mut locals, function.parameters.clone());
    list_terms(&mut locals, function.variables.clone());
    are_listed(function, &locals, List::new(terms))
}

fn list_terms(index: &mut ItemIndex, mut types: List<'_, Ty>)
    ensures {
        (term : ℕ)
        → is_listed index.new term
          ≡ is_listed index.old term || has_generic term (map ty_of types)
    }
{
    while let Some(ty) = types.next() {
        list_term(index, ty);
    }
}

fn list_term(index: &mut ItemIndex, ty: Ty)
    ensures {
        (term : ℕ)
        → is_listed index.new term ≡ is_listed index.old term || is_generic term (ty_of ty)
    }
{
    if let Ty::Term(term) = ty {
        index.insert(ItemId::from_bits(term as u64), 0);
    }
}

fn are_listed(function: &Function<'_>, locals: &ItemIndex, mut terms: List<'_, TermIndex>) -> bool
    requires { (term : ℕ) → is_listed locals.now term ≡ true → IsLocalType function.now term }
    ensures { result ≡ true → Each (IsLocalType function.now) terms }
{
    while let Some(term) = terms.next() {
        let is_listed = locals.get(ItemId::from_bits(term as u64)).is_some();
        if !is_listed && !is_term(function.result, term) {
            return false;
        }
    }
    true
}

fn are_found(function: &Function<'_>, mut terms: List<'_, TermIndex>) -> bool
    ensures { result ≡ true → Each (IsLocalType function.now) terms }
{
    while let Some(term) = terms.next() {
        if !is_local(function, term) {
            return false;
        }
    }
    true
}

fn is_local(function: &Function<'_>, term: TermIndex) -> bool
    ensures { result ≡ true → IsLocalType function.now term }
{
    is_term(function.result, term)
        || has_term(function.parameters.clone(), term)
        || has_term(function.variables.clone(), term)
}

fn has_term(mut types: List<'_, Ty>, term: TermIndex) -> bool
    ensures { result ≡ has_generic term (map ty_of types) }
{
    while let Some(ty) = types.next() {
        if is_term(ty, term) {
            return true;
        }
    }
    false
}

fn is_term(ty: Ty, term: TermIndex) -> bool
    ensures { result ≡ is_generic term (ty_of ty) }
{
    match ty {
        Ty::Term(own) => own == term,
        _ => false,
    }
}
