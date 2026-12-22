// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds the terms that needn't be evaluated. A mistake here could lose an answer, but not give a
//! wrong one.

use mir::{Element, Generics, List, Term, TermIndex, Ty};

/// Marks each of an item's parameters and terms that `wanted` isn't made from.
pub(crate) fn unused_terms(generics: &Generics<'_>, wanted: TermIndex) -> Vec<bool> {
    let mut terms = Vec::with_capacity(generics.terms.len());
    for term in generics.terms.copy() {
        terms.push(term);
    }

    let first = generics.parameter_count as usize;
    let mut unused = vec![true; first + terms.len()];
    use_index(&mut unused, wanted);

    for position in (0..terms.len()).rev() {
        if !unused[first + position] {
            use_parts(&mut unused, &terms[position]);
        }
    }
    unused
}

fn use_parts(unused: &mut [bool], term: &Term<'_>) {
    match term {
        Term::Const(_) => {}
        Term::Type(ty) | Term::FixedArray(ty, _) | Term::FixedSimd(ty, _) | Term::MaybeUninit(ty) =>
            {
                if let Ty::Term(index) = *ty {
                    use_index(unused, index);
                }
            }
        Term::Array(element, count) | Term::Simd(element, count) => {
            use_index(unused, *element);
            use_index(unused, *count);
        }
        Term::Named(_, arguments) | Term::Impl(_, arguments) => use_all(unused, arguments),
        Term::Part(witness, _) => use_index(unused, *witness),
        Term::Apply(witness, arguments) => {
            use_index(unused, *witness);
            use_all(unused, arguments);
        }
    }
}

fn use_all(unused: &mut [bool], indices: &List<'_, TermIndex>) {
    for index in indices.copy() {
        use_index(unused, index);
    }
}

fn use_index(unused: &mut [bool], index: TermIndex) {
    if (index as usize) < unused.len() {
        unused[index as usize] = false;
    }
}
