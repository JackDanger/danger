// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Terms that have values in any program.

ghost {
  from Rattle.codegen.specs.Internal.Copies use
    AlwaysEvaluate, AreBelow, AreEvident, IsBelow, IsEvident
};
ghost { from Rattle.mir.specs.Items use generics_of };
ghost { from RattleLanguage.Options use traverse };
ghost { from RattleLanguage.Types use lookup };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from std.Option use some };

use mir::{Generics, List, Term, TermIndex, Ty};

#[never_panics]
pub fn have_values(generics: &Generics<'_>) -> bool
    ensures { IsTrue result → AlwaysEvaluate (generics_of generics.now) }
{
    if generics.parameter_count != 0 {
        return false;
    }
    are_evident(generics.terms.clone())
}

/// The same, and these of them are a callee's arguments.
#[never_panics]
pub(super) fn have_arguments(generics: &Generics<'_>, indices: &[TermIndex]) -> bool
    ensures {
        IsTrue result
        → (values : AlwaysEvaluate (generics_of generics.now)) × (arguments : _)
          × (traverse (lookup values.environment) indices.now ≡ some arguments)
    }
{
    let count = generics.terms.len();
    if generics.parameter_count != 0 || count > u32::MAX as usize {
        return false;
    }
    if !are_below(List::new(indices), count as u32) {
        return false;
    }
    are_evident(generics.terms.clone())
}

#[never_panics]
fn are_evident<'a>(mut terms: List<'a, Term<'a>>) -> bool
    ensures { IsTrue result → AreEvident 0 terms }
{
    let mut count = 0u32;
    while let Some(term) = terms.next() {
        if count == u32::MAX {
            return false;
        }
        if !is_evident(term, count) {
            return false;
        }
        count += 1;
    }
    true
}

#[never_panics]
fn is_evident(term: Term<'_>, count: u32) -> bool
    ensures { IsTrue result → IsEvident count term }
{
    match term {
        Term::Type(ty) => is_below(ty, count),
        Term::FixedArray(ty, _) => is_below(ty, count),
        Term::FixedSimd(ty, _) => is_below(ty, count),
        Term::MaybeUninit(ty) => is_below(ty, count),
        Term::Named(_, arguments) => are_below(arguments, count),
        Term::Impl(_, arguments) => are_below(arguments, count),
        Term::Const(_) => true,
        _ => false,
    }
}

#[never_panics]
fn is_below(ty: Ty, count: u32) -> bool
    ensures { IsTrue result → IsBelow count ty }
{
    match ty {
        Ty::Term(index) => index < count,
        _ => true,
    }
}

#[never_panics]
fn are_below(mut indices: List<'_, TermIndex>, count: u32) -> bool
    ensures { IsTrue result → AreBelow count indices }
{
    while let Some(index) = indices.next() {
        if index >= count {
            return false;
        }
    }
    true
}
