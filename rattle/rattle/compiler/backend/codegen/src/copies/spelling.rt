// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether one item's terms are written among another's.

ghost {
  from Rattle.codegen.specs.Internal.Spelling use
    AreAmong, AreIndicesAt, IsAmong, IsIndexAt, IsTermAt, IsTypeAt
};
ghost { from RattleLemmas.Tests use IsTrue };

use mir::{List, Term, TermIndex, Ty};

#[never_panics]
pub(super) fn are_among<'a>(places: &[u32], own: &[Term<'_>], mut terms: List<'a, Term<'a>>) -> bool
    ensures { IsTrue result → AreAmong places.now own.now 0 terms }
{
    let mut index = 0u32;
    while let Some(term) = terms.next() {
        if index == u32::MAX || !is_among(places, own, index, &term) {
            return false;
        }
        index += 1;
    }
    true
}

#[never_panics]
fn is_among(places: &[u32], own: &[Term<'_>], index: u32, term: &Term<'_>) -> bool
    ensures { IsTrue result → IsAmong places.now own.now index term.now }
{
    if index as usize >= places.len() {
        return false;
    }
    let place = places[index as usize];
    if place as usize >= own.len() {
        return false;
    }
    is_term_at(places, index, place, term, &own[place as usize])
}

#[never_panics]
fn is_term_at(places: &[u32], count: u32, below: u32, a: &Term<'_>, b: &Term<'_>) -> bool
    ensures { IsTrue result → IsTermAt places.now count below a.now b.now }
{
    match (a, b) {
        (Term::Type(a), Term::Type(b)) => is_type_at(places, count, below, *a, *b),
        (Term::FixedArray(a, m), Term::FixedArray(b, n)) => {
            *m == *n && is_type_at(places, count, below, *a, *b)
        }
        (Term::FixedSimd(a, m), Term::FixedSimd(b, n)) => {
            *m == *n && is_type_at(places, count, below, *a, *b)
        }
        (Term::MaybeUninit(a), Term::MaybeUninit(b)) => is_type_at(places, count, below, *a, *b),
        (Term::Named(a, m), Term::Named(b, n)) => {
            a.to_bits() == b.to_bits() && are_indices_at(places, count, below, m.clone(), n.clone())
        }
        (Term::Impl(a, m), Term::Impl(b, n)) => {
            a.to_bits() == b.to_bits() && are_indices_at(places, count, below, m.clone(), n.clone())
        }
        (Term::Const(m), Term::Const(n)) => *m == *n,
        _ => false,
    }
}

#[never_panics]
fn is_type_at(places: &[u32], count: u32, below: u32, a: Ty, b: Ty) -> bool
    ensures { IsTrue result → IsTypeAt places.now count below a b }
{
    let Ty::Term(index) = a else {
        return is_same_scalar(a, b);
    };
    let Ty::Term(place) = b else {
        return false;
    };
    is_index_at(places, count, below, index, place)
}

#[never_panics]
fn is_same_scalar(a: Ty, b: Ty) -> bool
    ensures { IsTrue result → b ≡ a }
{
    match (a, b) {
        (Ty::Unit, Ty::Unit)
        | (Ty::Bool, Ty::Bool)
        | (Ty::Usize, Ty::Usize)
        | (Ty::Isize, Ty::Isize)
        | (Ty::RawPointer, Ty::RawPointer)
        | (Ty::NonNull, Ty::NonNull) => true,
        (Ty::Int(a), Ty::Int(b)) => a as u8 == b as u8,
        (Ty::Float(a), Ty::Float(b)) => a as u8 == b as u8,
        (Ty::MaybeNan(a), Ty::MaybeNan(b)) => a as u8 == b as u8,
        _ => false,
    }
}

#[never_panics]
pub(super) fn are_indices_at(
    places: &[u32],
    count: u32,
    below: u32,
    mut indices: List<'_, TermIndex>,
    mut found: List<'_, TermIndex>,
) -> bool
    ensures { IsTrue result → AreIndicesAt places.now count below indices found }
{
    while let Some(index) = indices.next() {
        let Some(place) = found.next() else {
            return false;
        };
        if !is_index_at(places, count, below, index, place) {
            return false;
        }
    }
    found.next().is_none()
}

#[never_panics]
fn is_index_at(places: &[u32], count: u32, below: u32, index: u32, place: u32) -> bool
    ensures { IsTrue result → IsIndexAt places.now count below index place }
{
    if index >= count || place >= below || index as usize >= places.len() {
        return false;
    }
    places[index as usize] == place
}
