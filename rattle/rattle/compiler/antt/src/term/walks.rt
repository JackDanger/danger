// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Walks over terms, by loops, so that a deep term needs no more stack.

ghost {
  from Rattle.antt.specs.Internal.Size use
    ShrinksAt, children_size, fields_size, later_size, nodes_left, size
};
ghost { from Rattle.core.specs.Traits.Iterator use Lifted };
ghost { from RattleLemmas.Lists use sum_by };

use crate::{Fields, Term};

/// A term's direct subterms, in order.
pub(super) enum Children<T, F> {
    None,
    One(T),
    Two(T, T),
    Fields(F),
}

impl Term {
    pub(super) fn children(&self) -> Children<&Term, &Fields>
        ensures {
            size self.now ≡ children_size (λ it. size it.now) (λ it. fields_size it.now) result + 1
        }
    {
        match self {
            Term::Global(_, _)
            | Term::GlobalAt(_, _, _)
            | Term::UniverseAt(_)
            | Term::LevelNumber(_)
            | Term::Local(_)
            | Term::Innermost(_)
            | Term::Variable(_)
            | Term::Number(_)
            | Term::WideNumber(_)
            | Term::Snippet(_)
            | Term::Universe(_)
            | Term::UniverseAboveLevel(_)
            | Term::UniverseOfBody
            | Term::OwnUniverse
            | Term::UniverseAboveBothLevels => Children::None,
            Term::Lambda(_, only) => Children::One(&**only),
            Term::Project(only, _) => Children::One(&**only),
            Term::Opened(only) => Children::One(&**only),
            Term::Apply(a, b) => Children::Two(&**a, &**b),
            Term::Pi(_, a, b) => Children::Two(&**a, &**b),
            Term::InstancePi(_, a, b) => Children::Two(&**a, &**b),
            Term::Let(_, a, b) => Children::Two(&**a, &**b),
            Term::LetInstance(a, b) => Children::Two(&**a, &**b),
            Term::Pair(a, b) => Children::Two(&**a, &**b),
            Term::OrElse(a, b) => Children::Two(&**a, &**b),
            Term::Tactic(_, fields) => Children::Fields(&**fields),
            Term::Cases(_, fields) => Children::Fields(&**fields),
            Term::RecordType(fields) => Children::Fields(&**fields),
            Term::Telescope(fields) => Children::Fields(&**fields),
            Term::Record(fields) => Children::Fields(&**fields),
            Term::Data(fields) => Children::Fields(&**fields),
            Term::Declared(fields) => Children::Fields(&**fields),
        }
    }

    pub(super) fn children_mut(&mut self) -> Children<&mut Term, &mut Fields>
        ensures before {
            size self.old ≡ children_size (λ it. size it.old) (λ it. fields_size it.old) result + 1
        }
        ensures after {
            size self.new ≡ children_size (λ it. size it.new) (λ it. fields_size it.new) result + 1
        }
    {
        match self {
            Term::Global(_, _)
            | Term::GlobalAt(_, _, _)
            | Term::UniverseAt(_)
            | Term::LevelNumber(_)
            | Term::Local(_)
            | Term::Innermost(_)
            | Term::Variable(_)
            | Term::Number(_)
            | Term::WideNumber(_)
            | Term::Snippet(_)
            | Term::Universe(_)
            | Term::UniverseAboveLevel(_)
            | Term::UniverseOfBody
            | Term::OwnUniverse
            | Term::UniverseAboveBothLevels => Children::None,
            Term::Lambda(_, only) => Children::One(&mut **only),
            Term::Project(only, _) => Children::One(&mut **only),
            Term::Opened(only) => Children::One(&mut **only),
            Term::Apply(a, b) => Children::Two(&mut **a, &mut **b),
            Term::Pi(_, a, b) => Children::Two(&mut **a, &mut **b),
            Term::InstancePi(_, a, b) => Children::Two(&mut **a, &mut **b),
            Term::Let(_, a, b) => Children::Two(&mut **a, &mut **b),
            Term::LetInstance(a, b) => Children::Two(&mut **a, &mut **b),
            Term::Pair(a, b) => Children::Two(&mut **a, &mut **b),
            Term::OrElse(a, b) => Children::Two(&mut **a, &mut **b),
            Term::Tactic(_, fields) => Children::Fields(&mut **fields),
            Term::Cases(_, fields) => Children::Fields(&mut **fields),
            Term::RecordType(fields) => Children::Fields(&mut **fields),
            Term::Telescope(fields) => Children::Fields(&mut **fields),
            Term::Record(fields) => Children::Fields(&mut **fields),
            Term::Data(fields) => Children::Fields(&mut **fields),
            Term::Declared(fields) => Children::Fields(&mut **fields),
        }
    }
}

/// What a walk has yet to visit.
#[derive(Drop)]
enum Later<T, F> {
    Term(T),
    Fields(F),
}

impl<T, F> Children<T, F> {
    /// The first goes on top.
    fn push_onto(self, later: &mut Vec<Later<T, F>>)
        ensures {
            (of_term : T → ℕ) (of_fields : F → ℕ)
            → sum_by (later_size of_term of_fields) later.new
              ≡ sum_by (later_size of_term of_fields) later.old
                + children_size of_term of_fields self
        }
    {
        match self {
            Children::None => {}
            Children::One(only) => later.push(Later::Term(only)),
            Children::Two(first, second) => {
                later.push(Later::Term(second));
                later.push(Later::Term(first));
            }
            Children::Fields(fields) => later.push(Later::Fields(fields)),
        }
    }
}

/// A term and all of its subterms, each before its children.
#[derive(Drop)]
pub struct Subterms<'t> {
    later: Vec<Later<&'t Term, &'t Fields>>,
}

impl<'t> Subterms<'t> {
    pub fn of(root: &'t Term) -> Self {
        Subterms {
            later: vec![Later::Term(root)],
        }
    }
}

impl<'t> Iterator for Subterms<'t> {
    type Item = &'t Term;

    ghost next_gives = {
        Lifted λ before item after. ShrinksAt item (nodes_left before.later) (nodes_left after.later)
    };
    ghost remaining = {
        record { at_most = λ it. nodes_left it.later; shrinks = λ _ _ _ step _. step.lower }
    };

    fn next(&mut self) -> Option<&'t Term> {
        let term = loop {
            match self.later.pop()? {
                Later::Term(term) => break term,
                Later::Fields(Fields::Empty) => {}
                Later::Fields(Fields::Field(_, term, rest)) => {
                    self.later.push(Later::Fields(&**rest));
                    break &**term;
                }
            }
        };

        term.children().push_onto(&mut self.later);
        Some(term)
    }
}

/// The same, to change them. It visits only the children of the terms that are entered.
#[derive(Drop)]
pub struct SubtermsMut<'t> {
    later: Vec<Later<&'t mut Term, &'t mut Fields>>,
}

impl<'t> SubtermsMut<'t> {
    pub fn of(root: &'t mut Term) -> Self {
        let mut later = Vec::new();
        later.push(Later::Term(root));
        SubtermsMut { later }
    }

    pub fn next(&mut self) -> Option<&'t mut Term> {
        loop {
            match self.later.pop()? {
                Later::Term(term) => return Some(term),
                Later::Fields(fields) => {
                    if let Fields::Field(_, term, rest) = fields {
                        self.later.push(Later::Fields(&mut **rest));
                        return Some(&mut **term);
                    }
                }
            }
        }
    }

    /// Visits its children next.
    pub fn enter(&mut self, term: &'t mut Term) {
        term.children_mut().push_onto(&mut self.later);
    }
}
