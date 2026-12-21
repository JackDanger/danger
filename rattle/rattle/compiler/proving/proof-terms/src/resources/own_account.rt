// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The body of a function whose spec binds the thread's account.
//!
//! Its goals name the account after each call that may change it, and know what that call says.

use super::accounts::Changing;
use crate::builder::{Builder, State};
use crate::callees::bounds::Called;
use crate::certificate::known::Entry;
use crate::flow::joins::Varying;
use crate::handles::Variable;
use crate::ownership::values::Typed;
use crate::terms::expr::Expr;
use crate::terms::instances::Type;

pub(crate) fn account_on<'a>(way: &State<'a>) -> Option<Expr<'a>> {
    Some(way.debts.own?.now.term)
}

impl<'a> Builder<'a> {
    fn set_account(&mut self, now: Expr<'a>) {
        if let Some(own) = &mut self.state.debts.own {
            own.now = Typed::fixed(now);
        }
    }

    // Calls

    /// That the account is above the heap's lock now.
    fn is_above_heap(&self) -> Expr<'a> {
        let x = self.exprs;
        let facts = [self.base_account(), x.refl(), self.state.debts.model];
        x.call("listed_above_heap", &facts)
    }

    fn on_top_if_above(&self, is_above: Expr<'a>) -> Expr<'a> {
        let x = self.exprs;
        let facts = [self.base_account(), x.refl(), x.the("after"), is_above];
        x.call("on_top_if_above", &facts)
    }

    /// For a call that only takes or pays this debt.
    fn on_top_by(&self, lemma: &str, debt: Expr<'a>, says: Expr<'a>) -> Expr<'a> {
        let (x, before) = (self.exprs, self.account_in(self.state.debts.model));
        let facts = [debt, before, x.the("after"), self.is_above_heap(), says];
        self.on_top_if_above(x.call(lemma, &facts))
    }

    pub(super) fn change_own_account(
        &mut self,
        it: &Changing<'_, 'a>,
        before: Typed<'a>,
        variable: Variable<'a>,
        ty: &Type<'a>,
    ) {
        let (x, triple) = (self.exprs, self.triple_at(it, before));
        let claim = self.triple_clause(triple, "requires", &it.values);
        let required = self.ask(&format!("{}-requires", it.name), claim);

        let is_above = Typed::fixed(x.call("AboveHeap", &[x.bound(triple.after)]));
        let sides = [
            Typed::apply(x, x.library("AboveHeap"), &[before]),
            self.ensures_that(it, triple, ty, is_above),
        ];
        let claim = Typed::apply(x, x.library("Entails"), &sides);
        let stays = self.ask(&format!("{}-above_heap", it.name), claim);
        let any = self.any_outcome(ty);
        let is_above = x.apply(
            stays,
            &[self.is_above_heap(), any.result, any.after, any.ensured],
        );

        self.show_triple(it, triple, required, self.on_top_if_above(is_above));
        let outcome = self.finish_triple(it, triple, variable, ty);
        self.set_account(outcome.after);
    }

    fn own_lock_ends(&mut self, it: &Changing<'_, 'a>, before: Typed<'a>) -> Expr<'a> {
        let x = self.exprs;
        self.resources.lock_tables.this_call = Some(self.call_at_limit(x.the("limit")));
        let ends = self.clause(
            it.called.function,
            "total_if",
            &it.called.arguments,
            &it.values,
        );
        self.resources.lock_tables.this_call = None;
        let ends = Typed {
            term: x.function(&["limit"], ends.term),
            path: x.function(&["limit"], ends.path),
        };
        let claim = Typed::apply(x, x.library("EndsWithin"), &[before, ends]);

        let why = self.own_or_in_debt(before);
        let ends = self.ask_if_ending(&format!("{}-ends", it.name), claim, why);
        x.constantly(x.function(&["relies"], ends))
    }

    fn own_or_in_debt(&self, now: Typed<'a>) -> Expr<'a> {
        let x = self.exprs;
        let facts = [
            self.base_account(),
            self.state.debts.model,
            now.term,
            x.along(now.path),
            self.own_if_free(x.the("relies")),
        ];
        x.call("own_or_in_debt", &facts)
    }

    pub(super) fn take_own_debt(
        &mut self,
        it: &Changing<'_, 'a>,
        before: Typed<'a>,
        variable: Variable<'a>,
        ty: &Type<'a>,
    ) {
        let (x, ends, limit) = (self.exprs, self.own_lock_ends(it, before), self.limit_now());
        let allowed = self.guard_allowed(it.called, it.name, &it.values, &it.decoded);
        let any = self.any_outcome(ty);
        let debt = self.debt_of(it.called, &[Typed::fixed(any.result)]).term;
        let on_top = self.on_top_by("above_when_taken", debt, x.field(any.ensured, "1"));
        self.show(self.change_goals([x.unit(), x.unit(), ends, allowed], on_top));

        let (model, ensured) = self.assume_change();
        let entry = self.begin_entry(it.name);
        let value = self.add_unknown(entry, "result", ty, model);
        self.note_acquired(entry, it, value.typed, limit, x.field(ensured, "0"));

        let after = self.add_account(entry, "account");
        let sides = [self.debt_of(it.called, &[value.typed]), before, after];
        let claim = Typed::apply(x, x.library("Acquires"), &sides);
        self.add_fact(entry, "acquires", claim, x.field(ensured, "1"));
        self.set_account(after.term);
        self.define(variable, ty, value);
        self.note_facts(entry, "range", variable, ty, value);
    }

    /// Gives the call's entry, and its result's model.
    pub(super) fn pay_own_debt(
        &mut self,
        before: Typed<'a>,
        called: &Called<'a>,
        name: &str,
        values: &[Typed<'a>],
        decoded: &[Expr<'a>],
    ) -> (Entry<'a>, Expr<'a>) {
        let (x, allowed) = (
            self.exprs,
            self.guard_allowed(called, name, values, decoded),
        );
        let debt = x.apply(self.debt_of(called, &[]).term, decoded);
        let on_top = self.on_top_by("above_when_paid", debt, x.lowered(x.the("says")));
        let ends = x.constantly(x.constantly(x.unit()));
        self.show(self.change_goals([x.unit(), x.unit(), ends, allowed], on_top));

        let (model, ensured) = self.assume_change();
        let entry = self.begin_entry(name);
        let after = self.add_account(entry, "account");
        let claim = self.is_paid(self.debt_of(called, values), before, after);
        self.add_fact(entry, "pays", claim, x.lowered(ensured));
        self.set_account(after.term);
        (entry, model)
    }

    pub(super) fn is_paid(
        &self,
        debt: Typed<'a>,
        before: Typed<'a>,
        after: Typed<'a>,
    ) -> Typed<'a> {
        let x = self.exprs;
        let paid = Typed::apply(x, x.library("paying"), &[debt, before]);
        self.equation(x.library("Account"), paid, after)
    }

    /// What a function that is `releasing` has to show at a `return`.
    pub(crate) fn own_debt_is_paid(&self) -> Option<Typed<'a>> {
        let (own, mut values) = (self.state.debts.own?, Vec::new());
        if !self.own.summary().releases() {
            return None;
        }
        for it in &self.state.parameters {
            values.push(it.original.typed);
        }
        let reader = self.cite_at(self.own, "debt", &self.itself().arguments);
        Some(self.is_paid(
            Typed::apply(self.exprs, reader, &values),
            own.first,
            own.now,
        ))
    }

    // Joins and loops

    pub(super) fn name_account(&mut self, entry: Entry<'a>) {
        let ty = self.exprs.library("Account");
        let now = self.add_varying(entry, "this-account", ty, Varying::Account);
        self.set_account(now);
    }

    pub(crate) fn join_accounts(&mut self, entry: Entry<'a>, ends: &[State<'a>]) {
        let mut differs = false;
        for end in ends {
            differs |= account_on(end) != account_on(&self.state);
        }
        if differs {
            self.name_account(entry);
        }
    }

    /// What a loop's invariant may read.
    pub(crate) fn own_accounts(&self) -> Vec<(&'static str, Expr<'a>)> {
        match self.state.debts.own {
            Some(own) => vec![
                ("first-account", own.first.term),
                ("this-account", own.now.term)
            ],
            None => Vec::new(),
        }
    }
}
