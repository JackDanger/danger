// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Compares a table's terms with another's.

ghost { from Rattle.mir_optimizer.specs.Steps.Comparing use AreListed, comparing };
ghost { from Rattle.mir_optimizer.specs.Terms use AreSameTerms, IsSameTerm, count_of };
ghost { from Rattle.stack.specs.Machine use lifted };
ghost { from Rattle.stack.specs.Pieces use in_pieces };
ghost { from Rattle.std_lemmas.specs.Maps use get };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from native.Bool use eqb as nat_eq };

use super::{Head, TermId, Terms};
use stack::{Machine, Step, run};
use std::collections::HashMap;

/// The pairs that have been found the same, so that a shared argument is compared once.
#[derive(Drop)]
pub struct Matches(HashMap<TermId, TermId>);

/// Two lists of terms to compare pairwise, and their tables.
#[derive(Clone, Copy)]
pub struct Lists<'x, 'a, 'b> {
    terms: &'x Terms<'a>,
    own: &'x [TermId],
    other: &'x Terms<'b>,
    others: &'x [TermId],
}

/// A pair whose arguments are being compared, and the terms after it.
type Waiting<'x, 'a, 'b> = (TermId, TermId, Lists<'x, 'a, 'b>);

type Next<'x, 'a, 'b> = Step<Lists<'x, 'a, 'b>, Waiting<'x, 'a, 'b>, bool>;

/// Whether two terms have the same structure. Their hashes play no part.
pub fn is_same_term(terms: &Terms<'_>, term: TermId, other: &Terms<'_>, other_term: TermId) -> bool
    requires own { term < count_of terms.now }
    requires other { other_term < count_of other.now }
    ensures { IsTrue result → IsSameTerm terms.now term other.now other_term }
{
    match arguments_of(terms, term, other, other_term) {
        Some(arguments) => run(&mut Matches(HashMap::new()), arguments),
        None => false,
    }
}

/// `None` if the heads or the numbers of arguments differ.
fn arguments_of<'x, 'a, 'b>(
    terms: &'x Terms<'a>,
    term: TermId,
    other: &'x Terms<'b>,
    other_term: TermId,
) -> Option<Lists<'x, 'a, 'b>>
    requires own { term < count_of terms.now }
    requires other { other_term < count_of other.now }
    ensures {
        IfSome result λ it.
          (it.terms.now ≡ terms.now)
          × (it.other.now ≡ other.now)
          × AreListed it
          × (AreSameTerms terms.now it.own.now other.now it.others.now
              → IsSameTerm terms.now term other.now other_term)
    }
{
    let (node, other_node) = (terms.node(term), other.node(other_term));
    let (own, others) = (node.arguments.as_slice(), other_node.arguments.as_slice());
    if !is_same_head(node.head, other_node.head) || own.len() != others.len() {
        return None;
    }
    Some(Lists {
        terms,
        own,
        other,
        others,
    })
}

impl<'x, 'a, 'b> Machine<Lists<'x, 'a, 'b>> for Matches {
    type Frame = Waiting<'x, 'a, 'b>;

    type Value = bool;

    ghost contract = { lifted (in_pieces comparing) };

    #[inline(always)]
    fn start(&mut self, lists: Lists<'x, 'a, 'b>) -> Next<'x, 'a, 'b> {
        let (Some((term, own)), Some((other_term, others))) = (
            lists.own.split_first(),
            lists.others.split_first(),
        ) else {
            return Step::Done(true);
        };
        let rest = Lists {
            own,
            others,
            ..lists
        };
        if is_matched(self, *term, *other_term) {
            return Step::Tail(rest);
        }
        match arguments_of(lists.terms, *term, lists.other, *other_term) {
            Some(arguments) => Step::Call(arguments, (*term, *other_term, rest)),
            None => Step::Done(false),
        }
    }

    #[inline(always)]
    fn resume(&mut self, waiting: Waiting<'x, 'a, 'b>, is_same: bool) -> Next<'x, 'a, 'b> {
        if !is_same {
            return Step::Done(false);
        }
        if !has_arguments(waiting.2.terms, waiting.0) {
            return Step::Tail(waiting.2);
        }
        self.0.insert(waiting.0, waiting.1);
        Step::Tail(waiting.2)
    }
}

/// A term with none is compared sooner than it is looked up.
fn has_arguments(terms: &Terms<'_>, term: TermId) -> bool
    requires { term < count_of terms.now }
{
    terms.node(term).arguments.len() > 0
}

fn is_same_head(head: Head, other: Head) -> bool
    ensures { IsTrue result → head ≡ other }
{
    head == other
}

fn is_matched(matches: &Matches, term: TermId, other_term: TermId) -> bool
    ensures { IsTrue result → get nat_eq matches.now.field-0 term ≡ Some other_term }
{
    match matches.0.get(&term) {
        Some(found) => *found == other_term,
        None => false,
    }
}
