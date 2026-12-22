// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A call that pays a guard's debt and may take another, and a loop that does so on its turns.

use super::accounts::Changing;
use super::held::{Held, debt_list};
use super::triples::{Outcome, Triple};
use super::unlocking::Lock;
use crate::builder::{Builder, State};
use crate::certificate::known::Entry;
use crate::handles::{Body, Variable};
use crate::ownership::values::Typed;
use crate::terms::expr::Expr;
use crate::terms::instances::Type;

impl<'a> Builder<'a> {
    /// If the callee's result has the guard's type, the thread then owes that one's debt.
    pub(super) fn swap_debt(
        &mut self,
        it: &Changing<'_, 'a>,
        lock: &Lock<'a>,
        variable: Variable<'a>,
        ty: &Type<'a>,
    ) {
        let entry = self.begin_entry(&format!("{}-account", it.name));
        let before = self.add_account(entry, "");
        let triple = self.triple_at(it, before);

        let claim = self.triple_clause(triple, "requires", &it.values);
        let required = self.ask_while_holding(it.name, lock, before, claim);
        let claim = self.ensures_that(it, triple, ty, self.is_swapped(lock, triple, ty));
        let swaps = self.ask(&format!("{}-releases", it.name), claim);

        let any = self.any_outcome(ty);
        let held = self.held_after(lock, it.name, (variable, ty), any);
        let on_top = self.taken_on_top(&held, self.taken_after(lock, ty, swaps, any));
        self.show_triple(it, triple, required, on_top);

        let outcome = self.finish_triple(it, triple, variable, ty);
        self.state.debts.held = self.held_after(lock, it.name, (variable, ty), outcome);
        self.state.debts.taken = self.taken_after(lock, ty, swaps, outcome);
    }

    pub(super) fn is_guard_of(&self, held: &Held<'a>, ty: &Type<'a>) -> bool {
        held.guard.ty == self.value_type(ty)
    }

    /// The goal `-requires`, which is told what the locks that are held say of the account.
    fn ask_while_holding(
        &mut self,
        name: &str,
        lock: &Lock<'a>,
        before: Typed<'a>,
        claim: Typed<'a>,
    ) -> Expr<'a> {
        let (x, (total_if, from_own)) = (self.exprs, self.total_if_as_written());
        let (own_call, limit) = (
            self.decoded_call(),
            self.guaranteed_call().field(x, "lock_limit"),
        );
        let parts = [
            limit,
            Typed::fixed(debt_list(x, &self.state.debts.held)),
            Typed::fixed(lock.held.term(x)),
            Typed::fixed(debt_list(x, &lock.rest)),
            before,
        ];
        let sides = [
            Typed::apply(x, x.call("HoldsDebt", &[total_if]), &parts),
            claim,
        ];

        let rest = [
            self.own_total_if(),
            total_if,
            x.field(own_call, "lock_limit"),
            from_own,
            x.the("entered"),
        ];
        let holds = x.apply(x.call("holds_debt", &lock.facts), &rest);
        let claim = Typed::apply(x, x.library("Entails"), &sides);
        x.apply(self.ask(&format!("{name}-requires"), claim), &[holds])
    }

    /// What a call's postcondition has to say.
    fn is_swapped(&self, lock: &Lock<'a>, triple: Triple<'a>, ty: &Type<'a>) -> Typed<'a> {
        let x = self.exprs;
        let (paid, after) = (lock.held.term(x), x.bound(triple.after));
        if !self.is_guard_of(&lock.held, ty) {
            return self.is_paid(Typed::fixed(paid), triple.before, Typed::fixed(after));
        }
        let (taken, between) = (
            lock.held.guard.debt_in(x, x.bound(triple.result)),
            x.call("paying", &[paid, triple.before.term]),
        );
        Typed::fixed(x.call("Acquires", &[taken, between, after]))
    }

    fn held_after(
        &self,
        lock: &Lock<'a>,
        name: &str,
        target: (Variable<'a>, &Type<'a>),
        outcome: Outcome<'a>,
    ) -> Vec<Held<'a>> {
        let (mut held, (variable, ty)) = (lock.rest.clone(), target);
        if self.is_guard_of(&lock.held, ty) {
            let guard = lock.held.guard;
            held.push(Held::new(
                name,
                guard,
                guard.debt_in(self.exprs, outcome.result),
                variable,
            ));
        }
        held
    }

    fn taken_after(
        &self,
        lock: &Lock<'a>,
        ty: &Type<'a>,
        swaps: Expr<'a>,
        outcome: Outcome<'a>,
    ) -> Expr<'a> {
        let x = self.exprs;
        let says = x.apply(swaps, &[outcome.result, outcome.after, outcome.ensured]);
        if self.is_guard_of(&lock.held, ty) {
            let debt = lock.held.guard.debt_in(x, outcome.result);
            x.apply(
                x.call("has_swapped", &lock.facts),
                &[debt, outcome.after, says],
            )
        } else {
            x.apply(x.call("has_given_up", &lock.facts), &[outcome.after, says])
        }
    }

    // Loops

    /// The head's entry has named what the loop changes. A loop with no measure can't be in debt.
    pub(crate) fn debts_at_head(&mut self, entry: Entry<'a>, body: Body<'a>, is_measured: bool) {
        if self.binds_account() {
            if self.has_locking_call(body) || self.reaches_releasing_drop() {
                self.name_account(entry);
            }
        } else if is_measured && self.holds_a_lock() && self.has_locking_call(body) {
            self.state.debts.held = self.held_at_head(body);
        }
    }

    /// Where the loop puts another guard in a variable, the debt is whichever that variable has.
    fn held_at_head(&self, body: Body<'a>) -> Vec<Held<'a>> {
        let mut held = self.state.debts.held.clone();
        for it in &mut held {
            if let Some(guard) = self.whole_guard(&self.state, it)
                && self.is_moved_into(guard, body)
            {
                it.debt = self.debt_in(&self.state, it, guard);
            }
        }
        held
    }

    fn has_locking_call(&self, body: Body<'a>) -> bool {
        for step in self.derivation.steps() {
            if body.points().contains(&step.point())
                && let Some(callee) = self.callee_summary(step)
                && callee.is_locking
            {
                return true;
            }
        }
        false
    }

    fn reaches_releasing_drop(&self) -> bool {
        for it in self.planned.uses() {
            if let Some(callee) = self.plan.summary(it.id())
                && callee.is_releasing_drop()
            {
                return true;
            }
        }
        false
    }

    fn is_moved_into(&self, variable: Variable<'a>, body: Body<'a>) -> bool {
        let mut is_moved = false;
        for step in self.derivation.steps() {
            if body.points().contains(&step.point()) {
                for it in &self.moves_in(self.function.statement(step.point())) {
                    is_moved |= it.to == variable;
                }
            }
        }
        is_moved
    }

    /// The variable that is a lock's guard, if it is held on every path.
    fn whole_guard(&self, state: &State<'a>, it: &Held<'a>) -> Option<Variable<'a>> {
        for holder in &it.holders {
            if let Some(binding) = state.binding(*holder)
                && binding.has_value
                && it.only_if.is_none()
                && self.is_guard_of(it, &binding.ty)
            {
                return Some(*holder);
            }
        }
        None
    }

    fn debt_in(&self, state: &State<'a>, it: &Held<'a>, guard: Variable<'a>) -> Expr<'a> {
        it.guard
            .debt_in(self.exprs, self.value_of(state, guard).typed.term)
    }

    /// The head's locks, with each debt that it reads off a guard as that guard now has it.
    pub(super) fn locks_for_head(&mut self, head: &State<'a>, name: &str) -> Vec<Held<'a>> {
        let mut wanted = head.debts.held.clone();
        for it in &mut wanted {
            if let Some(guard) = self.whole_guard(head, it)
                && it.debt == self.debt_in(head, it, guard)
            {
                it.debt = self.debt_in(&self.state, it, guard);
                self.restate_debt(guard, it.debt, name);
            }
        }
        wanted
    }

    fn restate_debt(&mut self, guard: Variable<'a>, debt: Expr<'a>, name: &str) {
        let (x, mut between) = (self.exprs, self.state.debts.held.clone());
        let position = self.lock_in(&[guard]).unwrap_or(between.len());
        let Some(it) = between.get_mut(position) else {
            return;
        };
        if it.term(x) == debt {
            return;
        }

        let claim = x.call("Equal", &[x.library("Debt"), it.term(x), debt]);
        it.debt = x.on(self.answer(&format!("{name}-debt"), claim));
        it.only_if = None;
        self.state.debts.taken = self
            .taken_along(&between)
            .forward(x, self.state.debts.taken);
        if let Some(it) = between.get_mut(position) {
            it.debt = debt;
        }
        self.state.debts.held = between;
    }
}
