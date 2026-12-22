// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Runs the generator on many items at once. An attempt changes nothing that another reads, so what it
//! gives doesn't depend on the number of threads.

use super::heaviest::{heaviest_first, in_order};
use super::{Gate, SolvedItem, Wanted, goals_of, statement_at, written};
use crate::Crate;
use crate::closures::inferring::BodyLevels;
use crate::generated::by_hand::Attempt;
use crate::generated::order::missing_uses;
use antt::Location;
use base::ItemId;
use elaborate::Elaborated;
use goals::Plan;
use known::Listing;
use pool::Pool;
use proof_terms::{Contracts, Proof, Unread, Unsupported, Written};
use std::collections::BTreeMap;
use std::sync::Mutex;
use types::ClosedItems;

#[derive(Clone, Copy)]
pub struct Generator<'a, 's> {
    pub source: &'a Crate<'s>,
    pub plan: &'a Plan<'a>,
    pub wanted: &'a BTreeMap<ItemId, Vec<Wanted<'a>>>,
    /// What `Invariants.antt` exports, and what is `pub` in or below it.
    pub declared: &'a [String],
    pub mentioned: &'a [String],
}

/// What is known of closures' contracts when an item is attempted.
#[derive(Drop)]
pub struct Closures<'c> {
    pub contracts: &'c Contracts,
    pub unread: Option<Unread<'c>>,
    /// The proofs that some were read off, each with whether it leaves a statement to the author.
    pub proofs: BTreeMap<ItemId, (Proof, bool)>,
}

/// An item, with what came of each goal of its bodies.
#[derive(Drop)]
pub struct Attempted<'a> {
    pub item: &'a Elaborated,
    pub outcomes: Vec<Outcome<'a>>,
}

#[derive(Drop)]
pub struct Outcome<'a> {
    pub body: ItemId,
    pub goal: &'a Wanted<'a>,
    pub proof: Result<Proof, Unsupported>,
    /// If the author wrote the body, its file and the advice for each statement that has no rule.
    pub authored: Option<(u32, Vec<(Location, String)>)>,
    pub is_lenient: bool,
    pub lacks_bound: bool,
}

/// Those not in use. A thread takes one, so that it doesn't test an item again for each body.
#[derive(Drop)]
pub struct Gates<'t> {
    items: ClosedItems<'t>,
    spare: Mutex<Vec<Gate<'t>>>,
}

impl<'t> Gates<'t> {
    #[never_panics]
    pub fn new(items: ClosedItems<'t>) -> Self {
        Gates {
            items,
            spare: Mutex::new(Vec::new()),
        }
    }

    #[never_panics]
    pub fn take(&self) -> Gate<'t> {
        let spare = self.spare.lock().pop();
        match spare {
            Some(gate) => gate,
            None => Gate::new(self.items),
        }
    }

    #[never_panics]
    pub fn give_back(&self, gate: Gate<'t>) {
        self.spare.lock().push(gate);
    }
}

impl<'a> Generator<'a, '_> {
    /// They come back in order. The first may be `done` already.
    #[never_panics]
    pub fn attempt_all(
        &self,
        items: &[(&'a SolvedItem<'a>, &'a BodyLevels)],
        done: Vec<Option<Attempted<'a>>>,
        contracts: &Contracts,
        gates: &Gates<'a>,
        pool: &Pool,
    ) -> Vec<Attempted<'a>> {
        let (mut left, mut solved) = (Vec::new(), Vec::new());
        for (position, it) in items.iter().enumerate() {
            if !matches!(done.get(position), Some(Some(_))) {
                left.push(*it);
                solved.push(it.0);
            }
        }
        let tasks = heaviest_first(&solved, pool);
        let made = pool.map(&tasks, |it| self.attempt_some(&left, it, contracts, gates));

        let (mut all, mut done) = (Vec::new(), done.into_iter());
        let mut made = in_order(made, left.len()).into_iter();
        for _ in items {
            if let Some(it) = done.next().flatten().or_else(|| made.next().flatten()) {
                all.push(it);
            }
        }
        all
    }

    #[never_panics]
    fn attempt_some(
        &self,
        items: &[(&'a SolvedItem<'a>, &'a BodyLevels)],
        positions: &[usize],
        contracts: &Contracts,
        gates: &Gates<'a>,
    ) -> Vec<(usize, Attempted<'a>)> {
        let (mut gate, mut all) = (gates.take(), Vec::new());
        for position in positions {
            if let Some((solved, levels)) = items.get(*position) {
                let closures = Closures {
                    contracts,
                    unread: None,
                    proofs: BTreeMap::new(),
                };
                all.push((
                    *position,
                    self.attempt_item(&mut gate, solved, levels, closures),
                ));
            }
        }
        gates.give_back(gate);
        all
    }

    #[never_panics]
    pub fn attempt_item(
        &self,
        gate: &mut Gate<'a>,
        solved: &'a SolvedItem<'a>,
        levels: &'a BodyLevels,
        closures: Closures<'_>,
    ) -> Attempted<'a> {
        Attempted {
            item: solved.item,
            outcomes: self.attempt_bodies(gate, solved, levels, closures),
        }
    }

    #[never_panics]
    fn attempt_bodies(
        &self,
        gate: &mut Gate<'a>,
        solved: &'a SolvedItem<'a>,
        levels: &'a BodyLevels,
        mut closures: Closures<'_>,
    ) -> Vec<Outcome<'a>> {
        let (item, mut outcomes) = (solved.item, Vec::new());
        for ((id, body), solution) in &solved.bodies {
            for goal in goals_of(self.wanted, *id) {
                let (mut marks, mut listing) = (gate.marks(), Listing::new());
                let attempt = Attempt {
                    plan: self.plan,
                    item,
                    function: &goal.function,
                    goal: goal.goal.as_str(),
                    body,
                    admitted: gate.admit(&mut marks, &mut listing, goal.callee.function, body),
                    solution,
                    own: &levels.own.items,
                    levels: levels.of(*id),
                    written: written(
                        item,
                        self.source,
                        *id,
                        goal.location.as_ref(),
                        goal.is_among(self.mentioned),
                        self.mentioned,
                        closures.contracts,
                        closures.unread,
                    ),
                    declared: self.declared,
                };
                let is_read = goal.function.id() == *id && !goal.function.is_second();
                let read = closures.proofs.remove(id).filter(|_| is_read);
                let (proof, may_advise) = match read.map_or_else(|| attempt.prove(), |it| Ok(it)) {
                    Ok((proof, leaves_statements)) => (Ok(proof), leaves_statements),
                    Err(unsupported) => (Err(unsupported), true),
                };
                outcomes.push(Outcome {
                    body: *id,
                    goal,
                    authored: advise(&attempt, &proof, may_advise),
                    proof,
                    is_lenient: solution.is_lenient(),
                    lacks_bound: lacks_bound(&attempt),
                });
            }
        }
        outcomes
    }
}

#[never_panics]
fn lacks_bound(attempt: &Attempt<'_>) -> bool {
    match attempt.plan.callee(attempt.function.id()) {
        Some(it) => {
            let stated = it.function.item().get();
            crate::closures::assumes_more(attempt.item, stated, attempt.solution)
        }
        None => false,
    }
}

#[never_panics]
fn advise(
    attempt: &Attempt<'_>,
    proof: &Result<Proof, Unsupported>,
    may_advise: bool,
) -> Option<(u32, Vec<(Location, String)>)> {
    let (plan, function, written) = (attempt.plan, attempt.function, attempt.written.as_ref()?);
    let is_accessor = function.uses().iter().any(|it| plan.is_destroy(it.id()));
    let advice = if is_accessor {
        missing_uses(plan, function, written.start)
    } else if may_advise {
        advice_for(attempt, proof, written)
    } else {
        Vec::new()
    };
    Some((written.file_number, advice))
}

#[never_panics]
fn advice_for(
    attempt: &Attempt<'_>,
    proof: &Result<Proof, Unsupported>,
    written: &Written<'_>,
) -> Vec<(Location, String)> {
    let mut located = Vec::new();
    let stopped = match proof {
        Ok(_) => None,
        Err(it) if it.is_flaw() => return located,
        Err(it) => Some((it.0, it.1)),
    };
    for it in &attempt.advise(stopped, written) {
        let statement = statement_at(Some(it.span), written.start, written.file_number);
        located.push((statement, it.text.clone()));
    }
    located
}
