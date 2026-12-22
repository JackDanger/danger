// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Calls and drops that release a lock.

use super::held::{Held, debt_list};
use crate::builder::Builder;
use crate::callees::bounds::Called;
use crate::handles::{Operand, Place, Statement};
use crate::ownership::values::Typed;
use crate::terms::expr::Expr;

/// A lock, and the others that are held with it.
#[derive(Drop)]
pub(crate) struct Lock<'a> {
    pub(super) held: Held<'a>,
    pub(super) rest: Vec<Held<'a>>,
    /// What each lemma about paying its debt takes first.
    pub(super) facts: [Expr<'a>; 6],
}

/// What a guard's drop pays from.
#[derive(Drop)]
pub(crate) enum Release<'a> {
    Lock(Lock<'a>),
    /// In a function whose own spec binds it.
    Account(Typed<'a>),
}

impl<'a> Builder<'a> {
    fn release_at(&self, position: usize) -> Option<Lock<'a>> {
        let (x, debts) = (self.exprs, &self.state.debts);
        let (mut older, mut newer) = (Vec::new(), Vec::new());
        for (index, it) in debts.held.iter().enumerate() {
            if index < position {
                older.push(it.clone());
            } else if position < index {
                newer.push(it.clone());
            }
        }

        let held = debts.held.get(position)?.clone();
        let facts = [
            self.base_account(),
            debt_list(x, &newer),
            held.term(x),
            debt_list(x, &older),
            self.account_in(debts.model),
            debts.taken,
        ];
        older.append(&mut newer);
        Some(Lock {
            held,
            rest: older,
            facts,
        })
    }

    /// The lock whose guard this call is given.
    pub(super) fn lock_passed(&self) -> Option<usize> {
        let mut moved = Vec::new();
        if let Statement::Call(_, _, operands) = self.function.statement(self.walk.point) {
            for operand in &self.function.operands(operands) {
                if let Operand::Move(variable) = *operand {
                    moved.push(variable);
                }
            }
        }
        self.lock_in(&moved)
    }

    /// If the guard came from somewhere unknown, such as a `Vec`, the call pays the newest debt whose guard
    /// isn't a variable of its own.
    pub(super) fn release_by_call(&self) -> Option<Lock<'a>> {
        if let Some(position) = self.lock_passed() {
            return self.release_at(position);
        }

        let mut newest = None;
        for (position, it) in self.state.debts.held.iter().enumerate() {
            if !self.is_in_own_variable(it) {
                newest = Some(position);
            }
        }
        self.release_at(newest?)
    }

    fn is_in_own_variable(&self, held: &Held<'a>) -> bool {
        for holder in &held.holders {
            if let Some(binding) = self.state.binding(*holder)
                && self.is_guard_of(held, &binding.ty)
            {
                return true;
            }
        }
        false
    }

    /// Any other drop of a guard goes by its plain contract, and pays nothing.
    pub(crate) fn release_by_drop(
        &self,
        place: Place<'a>,
        called: &Called<'a>,
    ) -> Option<Release<'a>> {
        if !called.function.summary().releases() || self.is_pinned_place(place) {
            return None;
        }
        if let Some(own) = self.state.debts.own {
            return Some(Release::Account(own.now));
        }
        let position = self.lock_in(&[self.function.places().root(place)])?;
        Some(Release::Lock(self.release_at(position)?))
    }

    fn is_its_debt(&self, it: &Lock<'a>, called: &Called<'a>, values: &[Typed<'a>]) -> Typed<'a> {
        self.equation(
            self.exprs.library("Debt"),
            self.debt_of(called, values),
            Typed::fixed(it.held.term(self.exprs)),
        )
    }

    /// Gives the result's model.
    pub(super) fn show_unlock(
        &mut self,
        it: Lock<'a>,
        called: &Called<'a>,
        name: &str,
        values: &[Typed<'a>],
        decoded: &[Expr<'a>],
    ) -> Expr<'a> {
        let x = self.exprs;
        let is_it = self.ask(
            &format!("{name}-releases"),
            self.is_its_debt(&it, called, values),
        );
        let debt = x.apply(self.debt_of(called, &[]).term, decoded);
        let paid = x.apply(x.call("has_paid", &it.facts), &[debt, is_it]);
        let allowed = self.guard_allowed(called, name, values, decoded);
        self.show_paid(it.rest, paid, false, allowed)
    }

    pub(crate) fn show_guard_drop(
        &mut self,
        release: Release<'a>,
        called: &Called<'a>,
        name: &str,
        value: Typed<'a>,
        decoded: Expr<'a>,
    ) {
        self.note_this_poll();
        match release {
            Release::Lock(it) => self.show_lock_drop(it, called, name, value, decoded),
            Release::Account(before) => {
                self.pay_own_debt(before, called, name, &[value], &[decoded]);
            }
        }
    }

    /// Code that uses only locks with no level needn't keep track of a guard's debt.
    fn show_lock_drop(
        &mut self,
        it: Lock<'a>,
        called: &Called<'a>,
        name: &str,
        value: Typed<'a>,
        decoded: Expr<'a>,
    ) {
        let (x, claim) = (self.exprs, self.is_its_debt(&it, called, &[value]));
        let is_it = self.ask_if_ending(&format!("{name}-releases"), claim, x.the("why"));
        let debt = x.apply(self.debt_of(called, &[]).term, &[decoded]);
        let rest = [debt, x.function(&["why"], is_it)];
        let paid = x.apply(
            x.apply(x.call("has_dropped", &it.facts), &[self.own_total_if()]),
            &rest,
        );
        let allowed = self.guard_allowed(called, name, &[value], &[decoded]);
        self.show_paid(it.rest, paid, true, allowed);
    }

    /// `paid` may still take what the function's own triple says of its first account.
    pub(super) fn show_paid(
        &mut self,
        rest: Vec<Held<'a>>,
        paid: Expr<'a>,
        takes_entered: bool,
        allowed: Expr<'a>,
    ) -> Expr<'a> {
        let (x, still) = (
            self.exprs,
            self.exprs.call(
                "still_taken",
                &[self.base_account(), debt_list(self.exprs, &rest)],
            ),
        );
        let taken = |entered: Expr<'a>, says: Expr<'a>| {
            x.apply(
                still,
                &[
                    x.lowered(says),
                    if takes_entered {
                        x.apply(paid, &[entered])
                    } else {
                        paid
                    },
                ],
            )
        };
        self.show_guard(
            x.constantly(x.constantly(x.unit())),
            allowed,
            &rest,
            taken(x.the("entered"), x.the("says")),
        );

        let (account, model, ensured) = (
            self.assume("account"),
            self.assume("returned"),
            self.assume("ensured"),
        );
        self.state.debts.held = rest;
        self.state.debts.model = account;
        self.state.debts.is_plain = Some(x.field(ensured, "2"));
        self.state.debts.taken = taken(x.field(ensured, "0"), x.field(ensured, "1"));
        model
    }
}
