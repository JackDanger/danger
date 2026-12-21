// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether a function and a static spell one type, each by its own terms.

ghost { from Rattle.mir.specs.Meaning use term_of, ty_of };
ghost { from Rattle.static_loads.specs.Scalars use AllSame };
ghost { use RattleLanguage.Syntax };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from RattleStaticReads.Folded use SameBefore, SameSpelling, SameTerm, SameType };
ghost { from native.List use get_elem? as get_elem__ };
ghost { from std.List use List, map };
ghost { from std.Option use some };

use crate::scalars::is_same_scalar;
use mir::{List, Term, TermIndex, Ty};

/// How many pairs of terms are compared.
const MAX_PAIRS: u32 = 32;

type Terms<'a> = List<'a, Term<'a>>;

type Pairs = Vec<(TermIndex, TermIndex)>;

pub(crate) fn is_same_type(own: &Terms<'_>, other: &Terms<'_>, a: Ty, b: Ty) -> bool
    ensures {
        IsTrue result → SameType (map term_of own.now) (map term_of other.now) (ty_of a) (ty_of b)
    }
{
    match (a, b) {
        (Ty::Term(i), Ty::Term(j)) => is_same_term(own, other, i, j),
        _ => is_same_scalar(a, b),
    }
}

/// The length of `whole`, if its terms make it an array of the scalar.
pub(crate) fn array_length(terms: &Terms<'_>, whole: Ty, element: Ty) -> Option<u64>
    ensures {
        IfSome result λ count.
          (own : List Syntax.Term)
          → SameType own (map term_of terms.now) (Syntax.array (ty_of element) count) (ty_of whole)
    }
{
    let Ty::Term(index) = whole else {
        return None;
    };
    let Term::FixedArray(made, count) = term_at(terms, index)? else {
        return None;
    };
    if !is_same_scalar(made, element) {
        return None;
    }
    Some(count)
}

fn is_same_term(own: &Terms<'_>, other: &Terms<'_>, i: TermIndex, j: TermIndex) -> bool
    ensures { IsTrue result → SameTerm (map term_of own.now) (map term_of other.now) i j }
{
    let mut pairs = Vec::new();
    pairs.push((i, j));
    for _turn in 0..MAX_PAIRS {
        let Some(pair) = pairs.pop() else {
            return true;
        };
        if !opens_alike(own, other, pair, &mut pairs) {
            return false;
        }
    }
    false
}

fn term_at<'a>(terms: &Terms<'a>, index: TermIndex) -> Option<Term<'a>>
    ensures { IfSome result λ it. get_elem__ (map term_of terms.now) index ≡ some (term_of it) }
{
    let mut rest = terms.clone();
    let mut left = index;
    while let Some(term) = rest.next() {
        if left == 0 {
            return Some(term);
        }
        left -= 1;
    }
    None
}

/// The two are alike if the pairs that this adds are.
fn opens_alike(
    own: &Terms<'_>,
    other: &Terms<'_>,
    pair: (TermIndex, TermIndex),
    pairs: &mut Pairs,
) -> bool
    ensures {
        IsTrue result
        → AllSame (map term_of own.now) (map term_of other.now) pairs.new
        → SameTerm (map term_of own.now) (map term_of other.now) pair.0 pair.1
          × AllSame (map term_of own.now) (map term_of other.now) pairs.old
    }
{
    let Some(first) = term_at(own, pair.0) else {
        return false;
    };
    let Some(second) = term_at(other, pair.1) else {
        return false;
    };
    match (first, second) {
        (Term::Type(a), Term::Type(b)) => is_same_scalar(a, b),
        (Term::FixedArray(a, m), Term::FixedArray(b, n)) => {
            m == n && same_element(own, pair.0, a, b)
        }
        // The optimizer writes the length in place.
        (Term::FixedArray(element, m), Term::Array(b, n)) => {
            let Ty::Term(a) = element else {
                return false;
            };
            is_length(other, pair.1, n, m)
                && add_pairs(pair, List::new(&[a]), List::new(&[b]), pairs)
        }
        (Term::Const(m), Term::Const(n)) => m == n,
        (Term::Named(a, left), Term::Named(b, right)) => {
            a.to_bits() == b.to_bits() && add_pairs(pair, left, right, pairs)
        }
        (Term::Array(a, m), Term::Array(b, n)) => {
            add_pairs(pair, List::new(&[a, m]), List::new(&[b, n]), pairs)
        }
        _ => false,
    }
}

fn is_length(terms: &Terms<'_>, below: TermIndex, at: TermIndex, count: u64) -> bool
    ensures {
        IsTrue result
        → (count < 2 ^ 32)
          × (at < below)
          × (get_elem__ (map term_of terms.now) at ≡ some (Syntax.const_term count))
    }
{
    if at >= below || count > u32::MAX as u64 {
        return false;
    }
    match term_at(terms, at) {
        Some(Term::Const(length)) => length == count,
        _ => false,
    }
}

/// The first may name the scalar by a term.
fn same_element(terms: &Terms<'_>, below: TermIndex, a: Ty, b: Ty) -> bool
    ensures {
        IsTrue result
        → (other : List Syntax.Term) (j count : ℕ)
        → SameSpelling
            (map term_of terms.now)
            other below j
            (Syntax.type_term (Syntax.array (ty_of a) count))
            (Syntax.type_term (Syntax.array (ty_of b) count))
    }
{
    let Ty::Term(at) = a else {
        return is_same_scalar(a, b);
    };
    if at >= below {
        return false;
    }
    let Some(Term::Type(named)) = term_at(terms, at) else {
        return false;
    };
    is_same_scalar(named, b)
}

fn add_pairs(
    below: (TermIndex, TermIndex),
    mut left: List<'_, TermIndex>,
    mut right: List<'_, TermIndex>,
    pairs: &mut Pairs,
) -> bool
    ensures {
        IsTrue result
        → (own other : List Syntax.Term) → AllSame own other pairs.new
        → SameBefore own other below.0 below.1 left right
          × AllSame own other pairs.old
    }
{
    if left.len() != right.len() || left.len() > MAX_PAIRS as usize {
        return false;
    }
    while let Some(a) = left.next() {
        let Some(b) = right.next() else {
            return false;
        };
        if a >= below.0 || b >= below.1 {
            return false;
        }
        pairs.push((a, b));
    }
    right.len() == 0
}
