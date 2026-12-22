// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What has been worked out in the function's scope.
//!
//! Every method of an impl needs the same witnesses, so a call asks about each of them many times.

use crate::builder::Builder;
use crate::terms::digests::are_equal;
use crate::terms::evaluated::Made;
use crate::terms::expr::{Expr, count};
use crate::terms::instances::Type;
use crate::terms::rows::{Key, Rows, mix};
use crate::terms::sizes::Sizes;
use crate::terms::sources::Sources;
use crate::terms::stated::Stated;
use statements::Region;
use std::cell::Cell;

#[derive(Drop)]
pub(crate) struct Recalled<'a> {
    pub(crate) sources: Sources<'a>,
    pub(super) stated: Stated<'a>,
    pub(super) sizes: Sizes<'a>,
    pub(super) made: Made<'a>,
    answers: Rows<Answer<'a>>,
    releases_a_lock: Cell<Option<bool>>,
}

#[derive(Clone, Copy, PartialEq)]
#[total]
pub(crate) enum Topic {
    Normalized,
    Fitted,
    ArgumentsOfTrait,
}

#[derive(Clone, Drop)]
pub(crate) struct Question<'a> {
    topic: Topic,
    types: Vec<Type<'a>>,
    lifetimes: Vec<Expr<'a>>,
    binders: Binders<'a>,
}

/// All that `translate_region` reads, apart from its arguments.
#[derive(Clone, Drop)]
struct Binders<'a> {
    function_depth: u32,
    arguments: u32,
    in_bound: Vec<(Region, Expr<'a>)>,
}

#[derive(Clone, Drop)]
struct Answer<'a> {
    question: Question<'a>,
    types: Vec<Type<'a>>,
}

impl<'a> Recalled<'a> {
    pub(crate) fn new() -> Self {
        Recalled {
            sources: Sources::new(),
            stated: Stated::new(),
            sizes: Sizes::new(),
            made: Made::new(),
            answers: Rows::new(),
            releases_a_lock: Cell::new(None),
        }
    }

    pub(crate) fn types_for(&self, question: &Question<'a>) -> Option<Vec<Type<'a>>> {
        Some(self.answers.find(question)?.types.clone())
    }

    pub(crate) fn type_for(&self, question: &Question<'a>) -> Option<Type<'a>> {
        self.answers.find(question)?.types.first().cloned()
    }
}

impl<'a> Question<'a> {
    pub(crate) fn add_arguments(&mut self, lifetimes: &[Expr<'a>], types: &[Type<'a>]) {
        self.lifetimes.extend_from_slice(lifetimes);
        self.types.extend_from_slice(types);
    }

    fn parameter_limit(&self) -> u32 {
        let mut limit = 0u32;
        for ty in &self.types {
            limit = limit.max(ty.digest.parameter_limit);
        }
        limit
    }
}

impl<'a> Binders<'a> {
    fn is(&self, other: &Binders<'a>) -> bool {
        for (one, another) in self.in_bound.iter().zip(other.in_bound.iter()) {
            if one.0 != another.0 || one.1 != another.1 {
                return false;
            }
        }
        self.in_bound.len() == other.in_bound.len()
            && self.function_depth == other.function_depth
            && self.arguments == other.arguments
    }
}

impl<'a> Key<Answer<'a>> for Question<'a> {
    fn hash(&self) -> u64 {
        let mut hash = 1u64;
        for ty in &self.types {
            hash = mix(hash, ty.digest.hash);
        }
        hash
    }

    fn is_of(&self, row: &Answer<'a>) -> bool {
        let other = &row.question;
        self.topic == other.topic
            && self.lifetimes == other.lifetimes
            && self.binders.is(&other.binders)
            && are_equal(&self.types, &other.types)
    }
}

impl<'a> Builder<'a> {
    pub(crate) fn question(&self, topic: Topic, about: &Type<'a>) -> Question<'a> {
        let described = &self.calling.described;
        Question {
            topic,
            types: vec![about.clone()],
            lifetimes: Vec::new(),
            binders: Binders {
                function_depth: self.function_depth,
                arguments: described.arguments,
                in_bound: described.in_bound.clone(),
            },
        }
    }

    /// It keeps nothing about a picked argument, since the next picking reuses its index.
    pub(crate) fn keep_answer(&self, question: &Question<'a>, types: Vec<Type<'a>>) {
        let own = count(self.function.generics().parameters().len());
        if question.parameter_limit() <= own && self.check_stated().is_ok() {
            let row = Answer {
                question: question.clone(),
                types,
            };
            self.recalled.answers.add(question, row);
        }
    }

    pub(crate) fn calls_a_release(&self) -> bool {
        if let Some(known) = self.recalled.releases_a_lock.get() {
            return known;
        }
        let found = self.plan.releases_a_lock(self.planned.uses());
        self.recalled.releases_a_lock.set(Some(found));
        found
    }
}
