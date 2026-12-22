// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An `async fn` that takes locks. Each poll tracks its own thread's account, and owes nothing when it ends.

use super::held::debt_list;
use super::locks::Debts;
use crate::Role;
use crate::builder::Builder;
use crate::certificate::cuts::carry;
use crate::terms::expr::Expr;

impl<'a> Builder<'a> {
    /// Comes just before an `await` or a `return`.
    pub(crate) fn set_account_aside(&mut self) {
        if !self.takes_locks() {
            return;
        }
        let (x, each) = (self.exprs, self.ask_if_any_is_owed());
        if let Some(is_plain) = self.state.debts.is_plain {
            self.show(x.apply(self.by_held("at_base_again", is_plain), &[each]));
        }
        self.state.debts = Debts::none(x);
        self.state.debts.is_plain = None;
    }

    pub(crate) fn take_up_account(&mut self) {
        self.state.debts = Debts::none(self.exprs);
    }

    // A cut is part of the future's type, so it can't name a poll's first account.

    pub(super) fn restate_poll_debts(&mut self, ties: &mut Vec<Expr<'a>>) {
        if self.state.debts.is_plain.is_none() {
            return;
        }
        let (x, held) = (self.exprs, debt_list(self.exprs, &self.state.debts.held));
        let owes = carry(x, x.call("OwesJust", &[held, self.state.debts.model]), ties);
        let both = x.apply(self.from_no_debts("with_base"), &[owes]);
        self.state.debts.taken = x.field(both, "0");
        self.state.debts.is_plain = Some(x.field(both, "1"));
    }

    pub(super) fn arrive_with_poll_debts(&self, ties: &mut Vec<Expr<'a>>) {
        if let Some(is_plain) = self.state.debts.is_plain {
            let lemma = self.from_no_debts("without_base");
            ties.push(self.exprs.apply(lemma, &[self.state.debts.taken, is_plain]));
        }
    }

    /// A poll that needn't end starts with no debts.
    fn from_no_debts(&self, lemma: &str) -> Expr<'a> {
        let (x, debts) = (self.exprs, &self.state.debts);
        let is_free = x.call(
            "owes_nothing_unless_total",
            &[x.the("entry"), self.never_total()],
        );
        let held = debt_list(x, &debts.held);
        x.call(lemma, &[self.base_account(), is_free, held, debts.model])
    }

    // The certificates

    /// The `AsyncFunction`, with this poll's account among its types.
    pub(crate) fn as_tracked(&self, function: Expr<'a>) -> Expr<'a> {
        if !self.takes_locks() {
            return function;
        }
        let (x, ty) = (self.exprs, self.resources.lock_tables.debts_type);
        x.call("tracked_by", &[x.the("tracker"), x.at(ty), function])
    }

    pub(crate) fn with_account_laws(&self, type_laws: Expr<'a>) -> Expr<'a> {
        let x = self.exprs;
        let laws = if self.takes_locks() {
            x.call("account_laws", &[x.the("tracker")])
        } else {
            x.library("untracked_laws")
        };
        x.given("account_laws", laws, type_laws)
    }

    /// Declares the claims. It also gives the fields of a `LockingPollCertificate`, but for its last.
    pub(crate) fn locking_poll_fields(
        &mut self,
        function: Expr<'a>,
    ) -> Vec<(&'static str, Expr<'a>)> {
        let (x, (callees, described)) = (self.exprs, self.declare_callees());
        let changing = self.declare_changing();
        let parts = [
            x.the("entry"),
            function,
            x.the("tracker"),
            callees,
            changing.list,
        ];
        let claims = x.field(x.call("locking_poll_scene", &parts), "claims");
        self.declare_inner("claims", Role::Abbreviation, x.library("Claims"), claims);
        vec![
            ("callees", callees),
            ("changing", changing.list),
            ("account_variable", self.debts_variable()),
            ("account_type", x.at(self.resources.lock_tables.debts_type)),
            ("described", described),
            ("changing_described", changing.proof),
            ("is_tracked", x.refl()),
        ]
    }
}
