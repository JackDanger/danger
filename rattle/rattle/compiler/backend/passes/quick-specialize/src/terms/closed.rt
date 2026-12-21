// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds closed terms that no function mentions, such as a witness's methods.

ghost { from Rattle.specializer.specs.Internal.Ids use HoldsTerms, IsQuestion, SameRecords };
ghost { from Rattle.specializer.specs.Internal.Results use IsInstance };
ghost { from Rattle.specializer.specs.Internal.Terms.Ids use AreBelow, CanHead };
ghost { from Rattle.specializer.specs.Internal.Terms.Steps use HasTable, Steps };
ghost { from RattleLemmas.Options use IfSome };

use crate::policy::exposed::{Head, Members, Question, Shopper};
use crate::table::NONE;
use crate::terms::{Kind, NOTHING, TermId, Terms, evaluate, fields, intern, make, recipes};

/// Gives the answer if it is a callee. A witness leads to more questions.
#[never_panics]
pub(crate) fn answer(
    terms: &mut Terms<'_>,
    question: &Question,
    shopper: &mut Shopper,
) -> Option<TermId>
    requires table { HasTable terms.old }
    requires question { IsQuestion (length terms.old.nodes) question.now }
    requires held { HoldsTerms shopper.old (length terms.old.nodes) }
    ensures steps { Steps terms.old terms.new λ _. IfSome result (IsInstance terms.new) }
    ensures held { HoldsTerms shopper.new (length terms.new.nodes) }
    ensures same { SameRecords shopper.old shopper.new }
{
    let open = term_for(terms, question);
    let environment = evaluate::environment(question.origin.instance);
    let value = evaluate::value(terms, open, environment);
    if value == NONE {
        return None;
    }
    let counts = member_counts(terms, value);
    shopper.add_members(value, counts, question.origin);
    as_instance(terms, value)
}

#[never_panics]
fn term_for(terms: &mut Terms<'_>, question: &Question) -> TermId
    requires { IsQuestion (length terms.old.nodes) question.now }
    ensures is_term { result < length terms.new.nodes }
    ensures steps { Steps terms.old terms.new λ _. ⊤ }
    ensures more { length terms.old.nodes ≤ length terms.new.nodes }
{
    let arguments = question.arguments.as_slice();
    match question.head {
        Head::Witness(term) => term,
        Head::Function(id) => {
            let item = terms.item(id);
            applied(terms, Kind::Function, item, arguments)
        }
        Head::Method(index) => applied(terms, Kind::Method, index, arguments),
        Head::Part(index) => applied(terms, Kind::Part, index, arguments),
        Head::Static(_) => NOTHING,
    }
}

#[never_panics]
fn applied(terms: &mut Terms<'_>, kind: Kind, payload: u32, arguments: &[TermId]) -> TermId
    requires head { CanHead kind payload terms.old.items }
    requires terms { AreBelow arguments.now (length terms.old.nodes) }
    ensures is_term { result < length terms.new.nodes }
    ensures steps { Steps terms.old terms.new λ _. ⊤ }
    ensures more { length terms.old.nodes ≤ length terms.new.nodes }
{
    let start = terms.pending.len();
    make::push_all(&mut terms.pending, arguments);
    intern::intern(terms, kind, payload, start)
}

/// How many parts and methods a witness has. Any other term has none.
#[never_panics]
fn member_counts(terms: &mut Terms<'_>, term: TermId) -> Members
    requires { term < length terms.old.nodes }
    ensures steps { Steps terms.old terms.new λ _. ⊤ }
    ensures more { length terms.old.nodes ≤ length terms.new.nodes }
{
    let node = terms.known(term);
    let none = Members {
        parts: 0,
        methods: 0,
        depth: node.depth,
    };
    let Kind::Impl = node.kind else {
        return none;
    };
    match recipes::recipe(terms, term) {
        Some(recipe) => Members {
            parts: recipe.first.len,
            methods: recipe.second.len,
            ..none
        },
        None => none,
    }
}

#[never_panics]
fn as_instance(terms: &mut Terms<'_>, term: TermId) -> Option<TermId>
    requires term { term < length terms.old.nodes }
    requires table { HasTable terms.old }
    ensures steps { Steps terms.old terms.new λ _. IfSome result (IsInstance terms.new) }
    ensures more { length terms.old.nodes ≤ length terms.new.nodes }
{
    if !fields::is_usable(terms, term) {
        return None;
    }
    match terms.known(term).kind {
        Kind::Function => Some(term),
        _ => None,
    }
}
