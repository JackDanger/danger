// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Releasing a lock that the function has no debt for, such as a plain `Mutex`.

use super::accounts::Changing;
use super::held::debt_list;
use crate::builder::Builder;
use crate::ownership::values::Typed;
use crate::terms::expr::Expr;

impl<'a> Builder<'a> {
    /// A list of debts computes away one that isn't owed, so this pays that as the oldest. It gives the
    /// result's model.
    pub(super) fn show_unowed_release(&mut self, it: &Changing<'_, 'a>) -> Expr<'a> {
        let (x, held) = (self.exprs, self.state.debts.held.clone());
        let debt = x.apply(self.debt_of(it.called, &[]).term, &it.decoded);
        let is_it = self.unowed_if_ending(it, debt);
        let paid = x.call(
            "has_dropped",
            &[
                self.base_account(),
                debt_list(x, &held),
                x.call("owed_if", &[x.truth(false), debt]),
                x.list(&[]),
                self.account_in(self.state.debts.model),
                self.state.debts.taken,
                self.own_total_if(),
                debt,
                x.function(&["why"], is_it),
            ],
        );
        let allowed = self.guard_allowed(it.called, it.name, &it.values, &it.decoded);
        self.show_paid(held, paid, true, allowed)
    }

    /// That the debt equals one that isn't owed, given `why` the call has to end.
    fn unowed_if_ending(&mut self, it: &Changing<'_, 'a>, debt: Expr<'a>) -> Expr<'a> {
        let (x, why) = (self.exprs, self.exprs.the("why"));
        if !self.is_total() && !self.holds_a_lock() {
            // There is no such reason, so there is no goal.
            let true_is_false = x.call("equal_back", &[x.call("only_owing", &[why])]);
            return x.along(x.call("held_if", &[x.on(true_is_false), debt]));
        }

        let stated = self.debt_of(it.called, &it.values);
        let claim = Typed::apply(x, x.library("IsUnowed"), &[stated]);
        let is_unowed = self.ask_if_ending(&format!("{}-owes_nothing", it.name), claim, why);
        x.along(x.call("owed_if", &[x.on(is_unowed), debt]))
    }
}
