// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The locals that point into one static whenever they have a value.

ghost { from Rattle.mir.specs.Bodies use statement_of };
ghost { from Rattle.static_loads.specs.Scalars use KeepsSteady, known_in };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from RattleStaticReads.Folded use Spares, nothing };
ghost { from std.Option use none };

use crate::pointers::{Pointers, no_pointers};
use crate::scalars::Statics;
use mir::{Body, Local, Operand, Preorder, Rvalue, Statement};
use std::collections::HashSet;

/// How far a chain of copies is followed.
const MAX_ROUNDS: u32 = 6;

/// A copy's target and source.
type Copied = (u64, u64);

#[derive(Drop)]
struct Search {
    found: Pointers,
    /// The locals that get some other value.
    others: HashSet<u64>,
}

impl Search {
    fn give_up(&mut self, local: u64) {
        self.found.remove(&local);
        self.others.insert(local);
    }

    /// Returns whether that is news.
    fn points(&mut self, local: u64, id: u64) -> bool {
        if self.others.contains(&local) {
            return false;
        }
        match self.found.insert(local, id) {
            None => true,
            Some(before) if before == id => false,
            Some(_) => {
                self.give_up(local);
                true
            }
        }
    }

    fn assigned(
        &mut self,
        target: Local,
        rvalue: &Rvalue<'_>,
        statics: &Statics<'_>,
        copies: &mut Vec<Copied>,
    ) {
        match rvalue {
            Rvalue::StaticPointer(id) if statics.read_only.contains_key(&id.to_bits()) => {
                self.points(target as u64, id.to_bits());
            }
            Rvalue::Operand(Operand::Copy(source)) => {
                copies.push((target as u64, *source as u64));
            }
            _ => self.give_up(target as u64),
        }
    }

    /// With `last`, a copy of any other local ends its target's claim. Returns whether one changed.
    fn follow_copies(&mut self, copies: &[Copied], last: bool) -> bool {
        let mut changed = false;
        for copy in copies {
            let (target, source) = *copy;
            if let Some(id) = self.found.get(&source) {
                let id = *id;
                changed |= self.points(target, id);
            } else if last && self.found.contains_key(&target) {
                self.give_up(target);
                changed = true;
            }
        }
        changed
    }

    fn settles(&mut self, copies: &[Copied], last: bool) -> bool {
        for _round in 0..MAX_ROUNDS {
            if !self.follow_copies(copies, last) {
                return true;
            }
        }
        false
    }
}

/// A guess, which the rewrite checks at each statement.
pub(crate) fn steady_in(body: Body<'_>, parameters: usize, statics: &Statics<'_>) -> Pointers {
    let mut search = Search {
        found: no_pointers(),
        others: HashSet::new(),
    };
    let mut copies = Vec::new();
    for parameter in 0..parameters {
        search.others.insert(parameter as u64);
    }
    let mut walk = Preorder::new(body, ());
    while let Some(statement) = &walk.next_untagged() {
        match statement {
            Statement::Assign(target, rvalue) => {
                search.assigned(*target, rvalue, statics, &mut copies);
            }
            Statement::Vector(target, ..)
            | Statement::Bulk(target, ..)
            | Statement::Call(target, ..)
            | Statement::ReadConstant(target, ..)
            | Statement::WithStorage(target, ..) => search.give_up(*target as u64),
            Statement::WithWitness(..) => return no_pointers(),
            _ => {}
        }
        walk.enter(statement, ());
    }
    search.settles(&copies, false);
    if search.settles(&copies, true) {
        search.found
    } else {
        no_pointers()
    }
}

pub(crate) fn is_free(steady: &Pointers, local: u64) -> bool
    ensures { IsTrue result → known_in steady.now local ≡ none }
{
    match steady.get(&local) {
        Some(_) => false,
        None => true,
    }
}

pub(crate) fn spares_first(steady: &Pointers, count: usize) -> bool
    ensures { IsTrue result → (x : ℕ) → x < count → known_in steady.now x ≡ none }
{
    for local in 0..count {
        if !is_free(steady, local as u64) {
            return false;
        }
    }
    true
}

/// Whether a steady target gets a pointer into its static.
pub(crate) fn keeps(steady: &Pointers, target: Local, found: Option<u64>) -> bool
    ensures { IsTrue result → KeepsSteady (known_in steady.now) target found }
{
    match (steady.get(&(target as u64)), found) {
        (None, _) => true,
        (Some(id), Some(other)) => *id == other,
        (Some(_), None) => false,
    }
}

fn has_none(steady: &Pointers) -> bool
    ensures { IsTrue result → known_in steady.now ≡ nothing }
{
    steady.is_empty()
}

pub(crate) fn spares(steady: &Pointers, statement: &Statement<'_>) -> bool
    ensures { IsTrue result → Spares (known_in steady.now) (statement_of statement.now) }
{
    match statement {
        Statement::Vector(target, ..) => is_free(steady, *target as u64),
        Statement::Bulk(target, ..) => is_free(steady, *target as u64),
        Statement::Call(target, ..) => is_free(steady, *target as u64),
        Statement::ReadConstant(target, ..) => is_free(steady, *target as u64),
        Statement::Store(..) => true,
        Statement::Exit(..) => true,
        Statement::Return(..) => true,
        Statement::Label(..) => true,
        Statement::Abort(..) => true,
        Statement::Unreachable => true,
        Statement::WithWitness(..) => has_none(steady),
        _ => false,
    }
}
