// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tests that an item's terms name only its parameters and earlier terms.

ghost {
  from Rattle.mir_library.specs.Ordered use
    AreBefore, HasTermsInOrder, IsDeclaredInOrder, NamesBefore, TypeNamesBefore, index_count
};
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Tests use IsTrue };

use mir::{Declaration, Generics, List, Method, Term, TermIndex, Ty};

pub fn has_terms_in_order(generics: &Generics<'_>) -> bool
    ensures { IsTrue result → HasTermsInOrder generics.now }
{
    let (mut count, mut terms) = (generics.parameter_count as u64, generics.terms.clone());
    while let Some(term) = terms.next() {
        if !names_before(&term, count) {
            return false;
        }
        count = count.saturating_add(1);
    }
    true
}

pub(crate) fn is_in_order(declaration: &Declaration<'_>) -> bool
    ensures { IsTrue result → IsDeclaredInOrder declaration.now }
{
    match declaration {
        Declaration::Type(it) => {
            has_terms_in_order(&it.generics)
                & fields_name_before(it.variants.clone(), index_count(&it.generics))
        }
        Declaration::Impl(it) => {
            let count = index_count(&it.generics);
            has_terms_in_order(&it.generics)
                & are_before(&it.parts, count)
                & methods_name_before(it.methods.clone(), count)
        }
        _ => true,
    }
}

fn index_count(generics: &Generics<'_>) -> u64
    ensures { result ≤ index_count generics.now }
{
    (generics.parameter_count as u64).saturating_add(generics.terms.len() as u64)
}

fn names_before(term: &Term<'_>, count: u64) -> bool
    ensures { IsTrue result → (more : ℕ) → count ≤ more → NamesBefore more term.now }
{
    match term {
        Term::Type(ty) | Term::FixedArray(ty, _) | Term::FixedSimd(ty, _) | Term::MaybeUninit(ty) =>
            type_names_before(*ty, count),
        Term::Named(_, arguments) | Term::Impl(_, arguments) => are_before(arguments, count),
        Term::Const(_) => true,
        Term::Array(first, second) | Term::Simd(first, second) => {
            ((*first as u64) < count) & ((*second as u64) < count)
        }
        Term::Part(witness, _) => (*witness as u64) < count,
        Term::Apply(witness, arguments) => {
            ((*witness as u64) < count) & are_before(arguments, count)
        }
    }
}

fn fields_name_before<'a>(mut variants: List<'a, List<'a, Ty>>, count: u64) -> bool
    ensures {
        IsTrue result → (more : ℕ) → count ≤ more → All (All (TypeNamesBefore more)) variants
    }
{
    while let Some(fields) = variants.next() {
        if !types_name_before(fields, count) {
            return false;
        }
    }
    true
}

fn methods_name_before<'a>(mut methods: List<'a, Method<'a>>, count: u64) -> bool
    ensures {
        IsTrue result
        → (more : ℕ) → count ≤ more
        → All (λ method. AreBefore more method.arguments) methods
    }
{
    while let Some(method) = methods.next() {
        if !are_before(&method.arguments, count) {
            return false;
        }
    }
    true
}

fn types_name_before(mut types: List<'_, Ty>, count: u64) -> bool
    ensures { IsTrue result → (more : ℕ) → count ≤ more → All (TypeNamesBefore more) types }
{
    while let Some(ty) = types.next() {
        if !type_names_before(ty, count) {
            return false;
        }
    }
    true
}

fn type_names_before(ty: Ty, count: u64) -> bool
    ensures { IsTrue result → (more : ℕ) → count ≤ more → TypeNamesBefore more ty }
{
    match ty {
        Ty::Term(index) => (index as u64) < count,
        _ => true,
    }
}

fn are_before(indices: &List<'_, TermIndex>, count: u64) -> bool
    ensures { IsTrue result → (more : ℕ) → count ≤ more → AreBefore more indices.now }
{
    let mut rest = indices.clone();
    while let Some(index) = rest.next() {
        if index as u64 >= count {
            return false;
        }
    }
    true
}
