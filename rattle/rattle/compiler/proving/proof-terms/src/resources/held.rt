// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The locks that are held at a point, and which guard goes with each.
//!
//! A release picks its lock by where the guard has been moved, and a goal says that this was right.

use crate::builder::{Builder, State};
use crate::certificate::known::Entry;
use crate::flow::flags::flag_in;
use crate::flow::joins::{Varying, unused_name};
use crate::handles::{Operand, Place, Rvalue, Statement, Variable};
use crate::ownership::values::Typed;
use crate::terms::expr::{Expr, Exprs};
use types::Access;

#[derive(Clone, Drop)]
pub(crate) struct Held<'a> {
    /// The call that took it.
    name: String,
    pub(super) guard: Guard<'a>,
    pub(super) debt: Expr<'a>,
    /// A drop flag's value, where it is held on only some paths.
    pub(super) only_if: Option<Expr<'a>>,
    /// The variables that its guard may be in.
    pub(super) holders: Vec<Variable<'a>>,
}

/// The type of a guard's values, and the function that gives one's debt.
#[derive(Clone, Copy)]
pub(super) struct Guard<'a> {
    pub(super) ty: Expr<'a>,
    pub(super) reader: Expr<'a>,
}

/// All or part of one variable goes into another.
#[derive(Clone, Copy)]
pub(super) struct Move<'a> {
    pub(super) from: Variable<'a>,
    pub(super) to: Variable<'a>,
    is_whole: bool,
}

/// A lock that some way into a join holds.
#[derive(Drop)]
pub(crate) struct JoinedLock<'a> {
    held: Held<'a>,
    /// What each way has for it.
    ways: Vec<Option<Held<'a>>>,
    /// The place whose drop flag says whether it is held.
    flagged: Option<Place<'a>>,
    /// Its debt needs a name at the join.
    is_new: bool,
}

impl<'a> Guard<'a> {
    pub(super) fn debt_in(self, x: &'a Exprs, value: Expr<'a>) -> Expr<'a> {
        x.apply(self.reader, &[value])
    }
}

impl<'a> Held<'a> {
    pub(super) fn new(name: &str, guard: Guard<'a>, debt: Expr<'a>, holder: Variable<'a>) -> Self {
        Held {
            name: String::from(name),
            guard,
            debt,
            only_if: None,
            holders: vec![holder],
        }
    }

    pub(super) fn term(&self, x: &'a Exprs) -> Expr<'a> {
        match self.only_if {
            Some(flag) => x.call("held_if", &[flag, self.debt]),
            None => self.debt,
        }
    }

    fn is_same(&self, other: &Held<'a>) -> bool {
        self.debt == other.debt && self.only_if == other.only_if
    }
}

/// The newest is first.
pub(super) fn debt_list<'a>(x: &'a Exprs, held: &[Held<'a>]) -> Expr<'a> {
    let mut listed = Vec::new();
    for it in held.iter().rev() {
        listed.push(it.term(x));
    }
    x.list(&listed)
}

pub(crate) fn debt_on<'a>(way: &State<'a>, position: usize) -> Option<Expr<'a>> {
    Some(way.debts.held.get(position)?.debt)
}

/// The locks that both lists have, in the same order.
fn common_locks<'a>(own: &[Held<'a>], others: &[Held<'a>]) -> Vec<Held<'a>> {
    let (mut common, mut next) = (Vec::new(), 0usize);
    for it in own {
        for (position, other) in others.iter().enumerate() {
            if next <= position && other.is_same(it) {
                common.push(it.clone());
                next = position.saturating_add(1);
                break;
            }
        }
    }
    common
}

fn moves_of<'a>(operands: &[Operand<'a>], to: Variable<'a>) -> Vec<Move<'a>> {
    let mut moves = Vec::new();
    for operand in operands {
        if let Operand::Move(from) = *operand {
            moves.push(Move {
                from,
                to,
                is_whole: true,
            });
        }
    }
    moves
}

impl<'a> Builder<'a> {
    /// The calls whose locks may be held, for a message.
    pub(crate) fn held_text(&self) -> String {
        let mut text = String::new();
        for held in &self.state.debts.held {
            let joint = if text.is_empty() { "" } else { ", " };
            text.push_str(&format!("{joint}`{}`", held.name));
        }
        text
    }

    // Guards

    pub(crate) fn follow_guards(&mut self, statement: Statement<'a>) {
        if !self.state.debts.held.is_empty() {
            for it in &self.moves_in(statement) {
                self.move_guards(it.from, it.to, it.is_whole);
            }
        }
    }

    pub(super) fn moves_in(&self, statement: Statement<'a>) -> Vec<Move<'a>> {
        let places = self.function.places();
        match statement {
            Statement::Assign(to, Rvalue::Take(place) | Rvalue::Borrow(Access::Owning, place)) => {
                let from = places.root(place);
                let is_whole = place == places.of(from);
                vec![Move { from, to, is_whole }]
            }
            Statement::Assign(to, Rvalue::Operand(operand)) => moves_of(&[operand], to),
            Statement::Assign(to, Rvalue::Construct(_, operands))
            | Statement::Call(to, _, operands) => moves_of(&self.function.operands(operands), to),
            Statement::Write(to, operand) | Statement::Replace(to, operand, _) => {
                moves_of(&[operand], places.root(to))
            }
            _ => Vec::new(),
        }
    }

    fn move_guards(&mut self, from: Variable<'a>, to: Variable<'a>, is_whole: bool) {
        for it in &mut self.state.debts.held {
            if it.holders.contains(&from) {
                it.holders
                    .retain(|holder| *holder != to && !(is_whole && *holder == from));
                it.holders.push(to);
            }
        }
    }

    /// The newest lock whose guard may be in one of these.
    pub(super) fn lock_in(&self, variables: &[Variable<'a>]) -> Option<usize> {
        let mut found = None;
        for (position, it) in self.state.debts.held.iter().enumerate() {
            if it.holders.iter().any(|holder| variables.contains(holder)) {
                found = Some(position);
            }
        }
        found
    }

    /// `is_it` says that the flag has this value.
    pub(crate) fn learn_held(&mut self, flag: Expr<'a>, is_set: bool, is_it: Expr<'a>) {
        let (mut between, mut after) = (self.state.debts.held.clone(), Vec::new());
        for it in &mut between {
            if it.only_if != Some(flag) {
                after.push(it.clone());
                continue;
            }
            it.only_if = None;
            if is_set {
                after.push(it.clone());
            }
            it.only_if = Some(self.exprs.on(is_it));
        }
        if self.takes_locks() {
            self.state.debts.taken = self
                .taken_along(&between)
                .forward(self.exprs, self.state.debts.taken);
            self.state.debts.held = after;
        }
    }

    /// A path of claims, which has the present one at an end.
    pub(super) fn taken_along(&self, between: &[Held<'a>]) -> Typed<'a> {
        Typed {
            term: self.has_taken(&self.state.debts.held),
            path: self.has_taken(between),
        }
    }

    // Locks with no level, which the list may gain or lose

    pub(super) fn ask_if_owed(&mut self, it: &Held<'a>) -> Expr<'a> {
        let claim = self.exprs.call("IsUnowed", &[it.term(self.exprs)]);
        self.answer(&format!("{}-owes_nothing", it.name), claim)
    }

    /// From the present claim to one about only the locks that are kept.
    fn keeping_only(&mut self, kept: &[Held<'a>]) -> Typed<'a> {
        let (x, mut between) = (self.exprs, self.state.debts.held.clone());
        for it in &mut between {
            if !kept.iter().any(|other| other.is_same(it)) {
                let is_unowed = self.ask_if_owed(it);
                it.debt = x.call("owed_if", &[x.on(is_unowed), it.term(x)]);
                it.only_if = None;
            }
        }
        self.taken_along(&between)
    }

    /// Each way to a loop's head has to hold the head's locks.
    pub(crate) fn hold_as_at(&mut self, head: &State<'a>, name: &str, way: &str) {
        if !self.takes_locks() {
            return;
        }
        let wanted = self.locks_for_head(head, &format!("{name}-{way}"));
        let common = common_locks(&self.state.debts.held, &wanted);

        let (x, taken) = (self.exprs, self.state.debts.taken);
        let has_common = self.keeping_only(&common).forward(x, taken);
        self.state.debts.held = wanted;
        self.state.debts.taken = self.keeping_only(&common).backward(x, has_common);
    }

    // Joins

    /// Nothing can release a lock that this way took, once its guard is gone.
    pub(crate) fn forget_lost_guards(&mut self, ends: &[State<'a>]) {
        let mut kept = Vec::new();
        for it in &self.state.debts.held {
            let mut is_common = true;
            for end in ends {
                is_common &= end.debts.held.iter().any(|other| other.is_same(it));
            }
            if is_common || self.share_a_holder(it, it) {
                kept.push(it.clone());
            }
        }

        if kept.len() < self.state.debts.held.len() {
            self.state.debts.taken = self
                .keeping_only(&kept)
                .forward(self.exprs, self.state.debts.taken);
            self.state.debts.held = kept;
        }
    }

    /// Gives every way the same number of locks, with a debt that isn't owed for each that it lacks.
    pub(crate) fn line_up_locks(
        &self,
        mut locks: Vec<JoinedLock<'a>>,
        ends: &mut Vec<State<'a>>,
    ) -> Vec<JoinedLock<'a>> {
        if ends.len() < 2 {
            return locks;
        }
        let x = self.exprs;
        for end in ends.iter_mut() {
            end.debts.held.clear();
        }

        for lock in &mut locks {
            let is_kept = lock
                .ways
                .iter()
                .all(|way| matches!(way, Some(it) if it.is_same(&lock.held)));
            if !is_kept {
                lock.flagged = self.flag_for(lock, ends);
            }
            let is_plain = !is_kept && lock.flagged.is_none();
            lock.is_new = is_plain || !is_kept && lock.is_new;

            for (position, end) in ends.iter_mut().enumerate() {
                let mut it = lock.held.clone();
                if let Some(Some(own)) = lock.ways.get(position) {
                    it.debt = if is_plain { own.term(x) } else { own.debt };
                    it.only_if = if is_plain { None } else { own.only_if };
                } else {
                    it.debt = x.library("no_debt");
                    it.only_if = None;
                }
                end.debts.held.push(it);
            }
        }
        locks
    }

    /// Two ways have the same lock if its debt is the same, or its guard is in the same variable.
    pub(crate) fn match_locks(&self, start: &State<'a>, ends: &[State<'a>]) -> Vec<JoinedLock<'a>> {
        let mut locks = Vec::new();
        for it in &start.debts.held {
            locks.push(JoinedLock::new(it, false));
        }

        for (way, end) in ends.iter().enumerate() {
            let (mut next, mut unmatched) = (0usize, Vec::new());
            for it in &end.debts.held {
                let is_old = start.debts.held.iter().any(|old| old.debt == it.debt);
                let mut position = next;
                while matches!(locks.get(position), Some(lock) if lock.held.debt != it.debt && (is_old || !self.share_a_holder(&lock.held, it)))
                {
                    position = position.saturating_add(1);
                }

                if position < locks.len() {
                    locks[position].add(way, it);
                    let mut newer = locks.split_off(position);
                    locks.append(&mut unmatched);
                    next = locks.len().saturating_add(1);
                    locks.append(&mut newer);
                } else {
                    let mut lock = JoinedLock::new(it, true);
                    lock.add(way, it);
                    unmatched.push(lock);
                }
            }
            locks.append(&mut unmatched);
        }

        locks.retain(|lock| !lock.ways.is_empty());
        for lock in &mut locks {
            lock.skip_to(ends.len());
        }
        locks
    }

    /// Debts keep their order. So if the ways take two guards in opposite orders, one guard gets two debts.
    pub(crate) fn note_reordered(&mut self, locks: &[JoinedLock<'a>]) {
        for one in locks {
            for other in locks {
                if !one.is_held_with(other) && self.share_a_holder(&one.held, &other.held) {
                    let name = one.held.name.clone();
                    self.resources.lock_tables.reordered.push(name);
                }
            }
        }
    }

    fn share_a_holder(&self, one: &Held<'a>, other: &Held<'a>) -> bool {
        for holder in &one.holders {
            if other.holders.contains(holder) && self.is_in_scope(*holder) {
                return true;
            }
        }
        false
    }

    /// A guard's drop flag, if it differs between the ways and says on each whether the lock is held.
    fn flag_for(&self, lock: &JoinedLock<'a>, ends: &[State<'a>]) -> Option<Place<'a>> {
        let x = self.exprs;
        for (flag, first) in &ends.first()?.flags {
            let mut agrees = lock
                .held
                .holders
                .contains(&self.function.places().root(flag.place));
            let mut differs = false;
            for (position, end) in ends.iter().enumerate() {
                let is_held = match lock.ways.get(position) {
                    Some(Some(it)) => it.only_if.unwrap_or(x.truth(true)),
                    _ => x.truth(false),
                };
                agrees &= matches!(flag_in(&end.flags, flag.place), Some(it) if it.term == is_held);
                differs |= is_held != first.term;
            }
            if agrees && differs {
                return Some(flag.place);
            }
        }
        None
    }

    /// The join's entry has named the flags.
    pub(crate) fn name_debts(&mut self, entry: Entry<'a>, locks: &[JoinedLock<'a>]) {
        let (mut held, mut names) = (Vec::new(), Vec::new());
        for (position, lock) in locks.iter().enumerate() {
            let mut it = lock.held.clone();
            if lock.is_new {
                let name = unused_name(&format!("{}-debt", it.name), &mut names);
                it.debt = self.add_varying(
                    entry,
                    &name,
                    self.exprs.library("Debt"),
                    Varying::Debt(position),
                );
                it.only_if = None;
            }
            if let Some(place) = lock.flagged {
                it.only_if = Some(self.flag_on(&self.state, place).term);
            }
            held.push(it);
        }
        self.state.debts.held = held;
    }
}

impl<'a> JoinedLock<'a> {
    fn new(held: &Held<'a>, is_new: bool) -> Self {
        JoinedLock {
            held: held.clone(),
            ways: Vec::new(),
            flagged: None,
            is_new,
        }
    }

    fn is_held_with(&self, other: &JoinedLock<'a>) -> bool {
        for (way, own) in self.ways.iter().enumerate() {
            if own.is_some() && matches!(other.ways.get(way), Some(Some(_))) {
                return true;
            }
        }
        false
    }

    fn skip_to(&mut self, way: usize) {
        while self.ways.len() < way {
            self.ways.push(None);
        }
    }

    fn add(&mut self, way: usize, it: &Held<'a>) {
        if self.ways.is_empty() {
            self.held.holders.clear();
        }
        self.held
            .holders
            .retain(|holder| !it.holders.contains(holder));
        self.held.holders.extend_from_slice(&it.holders);
        self.is_new |= it.debt != self.held.debt;

        self.skip_to(way);
        self.ways.push(Some(it.clone()));
    }
}
