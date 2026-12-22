// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The terms that `statements` has written in the function's scope, so that each is written once.

use crate::builder::Builder;
use crate::callees::generic::Picking;
use crate::terms::digests::are_equal;
use crate::terms::expr::{Expr, Word};
use crate::terms::instances::Type;
use crate::terms::rows::{Key, Rows, mix};
use base::ItemId;
use std::slice::from_ref;
use types::Level;

/// What is said of some arguments.
#[derive(Clone, Copy, PartialEq)]
#[total]
pub(crate) enum About<'a> {
    ValueType,
    Concrete,
    Members,
    GoalMembers,
    /// Of this function.
    Generics(ItemId),
    /// Of this function, a definition of it or of its impl.
    Definition(ItemId, ItemId, Word<'a>),
}

/// What decides a term.
#[derive(Clone, Copy)]
pub(crate) struct Wanted<'w, 'a> {
    about: About<'a>,
    levels: &'w [Level],
    lifetimes: &'w [Expr<'a>],
    types: &'w [Type<'a>],
    picking: &'w [Picking<'a>],
}

#[derive(Clone, Drop)]
struct Written<'a> {
    about: About<'a>,
    levels: Vec<Level>,
    lifetimes: Vec<Expr<'a>>,
    types: Vec<Type<'a>>,
    /// Of each picking.
    members: Vec<ItemId>,
    witnesses: Vec<Type<'a>>,
    term: Expr<'a>,
}

impl<'a> Key<Written<'a>> for Wanted<'_, 'a> {
    fn hash(&self) -> u64 {
        let mut hash = match self.about {
            About::ValueType => 1,
            About::Concrete => 2,
            About::Members => 3,
            About::GoalMembers => 4,
            About::Generics(function) => function.to_bits(),
            About::Definition(_, item, part) => mix(item.to_bits(), part.number() as u64),
        };
        for ty in self.types {
            hash = mix(hash.rotate_left(5), ty.digest.hash);
        }
        mix(hash, 1)
    }

    fn is_of(&self, row: &Written<'a>) -> bool {
        self.about == row.about
            && self.levels == row.levels.as_slice()
            && self.lifetimes == row.lifetimes.as_slice()
            && are_equal(self.types, &row.types)
            && self.picks_as(row)
    }
}

impl<'a> Wanted<'_, 'a> {
    fn row(&self, term: Expr<'a>) -> Written<'a> {
        let (mut members, mut witnesses) = (Vec::new(), Vec::new());
        for it in self.picking {
            members.push(it.member.id());
            witnesses.push(it.witness.clone());
        }
        Written {
            about: self.about,
            levels: self.levels.to_vec(),
            lifetimes: self.lifetimes.to_vec(),
            types: self.types.to_vec(),
            members,
            witnesses,
            term,
        }
    }

    fn picks_as(&self, row: &Written<'a>) -> bool {
        for (it, member) in self.picking.iter().zip(row.members.iter()) {
            if it.member.id() != *member {
                return false;
            }
        }
        for (it, witness) in self.picking.iter().zip(row.witnesses.iter()) {
            if !are_equal(from_ref(&it.witness), from_ref(witness)) {
                return false;
            }
        }
        self.picking.len() == row.members.len()
    }
}

#[derive(Drop)]
pub(crate) struct Stated<'a>(Rows<Written<'a>>);

impl<'a> Stated<'a> {
    pub(crate) fn new() -> Self {
        Stated(Rows::new())
    }
}

impl<'a> Builder<'a> {
    /// There is none while a `dyn` is open, or if writing a term again has to number its variables again.
    pub(crate) fn wanted<'w>(
        &'w self,
        about: About<'a>,
        levels: &'w [Level],
        lifetimes: &'w [Expr<'a>],
        types: &'w [Type<'a>],
    ) -> Option<Wanted<'w, 'a>> {
        if self.openings.current().is_some() || self.keeps_numbers {
            return None;
        }
        Some(Wanted {
            about,
            levels,
            lifetimes,
            types,
            picking: &self.calling.picking,
        })
    }

    pub(crate) fn already_stated(&self, wanted: Option<Wanted<'_, 'a>>) -> Option<Expr<'a>> {
        Some(self.recalled.stated.0.find(&wanted?)?.term)
    }

    /// Gives the term back.
    pub(crate) fn keep_stated(&self, wanted: Option<Wanted<'_, 'a>>, term: Expr<'a>) -> Expr<'a> {
        if let Some(it) = wanted
            && self.check_stated().is_ok()
        {
            self.recalled.stated.0.add(&it, it.row(term));
        }
        term
    }
}
