// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A call by a triple that binds the thread's account, in a function that tracks its own.

use super::accounts::Changing;
use crate::builder::Builder;
use crate::handles::Variable;
use crate::ownership::values::Typed;
use crate::terms::expr::{Binder, Expr};
use crate::terms::instances::Type;

/// The callee's triple, and what each of its clauses takes first.
#[derive(Clone, Copy)]
pub(super) struct Triple<'a> {
    rule: Expr<'a>,
    pub(super) before: Typed<'a>,
    this_call: Typed<'a>,
    /// What a goal about its postcondition binds. They are fresh, as the answer is used under later calls.
    pub(super) result: Binder<'a>,
    pub(super) after: Binder<'a>,
}

/// What a call has left, and the proof of its postcondition.
#[derive(Clone, Copy)]
pub(super) struct Outcome<'a> {
    pub(super) result: Expr<'a>,
    pub(super) after: Expr<'a>,
    pub(super) ensured: Expr<'a>,
}

impl<'a> Builder<'a> {
    pub(super) fn triple_at(&mut self, it: &Changing<'_, 'a>, before: Typed<'a>) -> Triple<'a> {
        let x = self.exprs;
        let rule = self.rule_of(
            it.called.function,
            &it.called.arguments,
            self.calling.call_ghosts.known.term,
        );
        let entry = self.begin_entry(&format!("{}-lock_limit", it.name));
        let limit = self.add_part(entry, "", x.library("Natural"), self.limit_now());
        Triple {
            rule,
            before,
            this_call: self.call_at_limit(limit),
            result: x.fresh("result"),
            after: x.fresh("after"),
        }
    }

    pub(super) fn call_at_limit(&self, limit: Expr<'a>) -> Typed<'a> {
        let sides = [self.guaranteed_call(), Typed::fixed(limit)];
        Typed::apply(self.exprs, self.exprs.library("with_lock_limit"), &sides)
    }

    pub(super) fn triple_clause(
        &self,
        triple: Triple<'a>,
        keyword: &str,
        values: &[Typed<'a>],
    ) -> Typed<'a> {
        self.rule_clause(
            triple.rule,
            keyword,
            triple.before,
            triple.this_call,
            values,
        )
    }

    /// That the postcondition gives a claim about the triple's `result` and `after`.
    pub(super) fn ensures_that(
        &self,
        it: &Changing<'_, 'a>,
        triple: Triple<'a>,
        ty: &Type<'a>,
        claim: Typed<'a>,
    ) -> Typed<'a> {
        let (x, mut values) = (self.exprs, it.values.clone());
        values.push(Typed::fixed(x.bound(triple.result)));
        values.push(Typed::fixed(x.bound(triple.after)));
        let sides = [self.triple_clause(triple, "ensures", &values), claim];
        let body = Typed::apply(x, x.library("Entails"), &sides);
        Typed {
            term: self.for_any_outcome(triple, ty, body.term),
            path: self.for_any_outcome(triple, ty, body.path),
        }
    }

    fn for_any_outcome(&self, triple: Triple<'a>, ty: &Type<'a>, claim: Expr<'a>) -> Expr<'a> {
        let x = self.exprs;
        let inner = x.pi(triple.after, x.library("Account"), claim);
        x.pi(triple.result, self.value_type(ty), inner)
    }

    /// The one that the checker's `on_top` binds.
    pub(super) fn any_outcome(&self, ty: &Type<'a>) -> Outcome<'a> {
        let x = self.exprs;
        Outcome {
            result: self.decode(ty, x.the("model")),
            after: x.the("after"),
            ensured: x.the("says"),
        }
    }

    /// `required` may use `entered`, and `on_top` is about `any_outcome`.
    pub(super) fn show_triple(
        &mut self,
        it: &Changing<'_, 'a>,
        triple: Triple<'a>,
        required: Expr<'a>,
        on_top: Expr<'a>,
    ) {
        let (x, name) = (self.exprs, it.name);
        let may_owe = if self.must_end() {
            x.unit()
        } else {
            self.ask_unowed(name)
        };
        let ends = self.triple_ends(it, triple);

        let effects = self.triple_clause(triple, "allows", &it.values);
        let allowed = if self.bans_more() {
            self.ask_within_limit(name, effects)
        } else {
            let passes_panic = self.ask_passes_panic(name, self.panics(effects));
            self.by_panics(passes_panic)
        };
        self.show(self.change_goals([may_owe, required, ends, allowed], on_top));
    }

    fn triple_ends(&mut self, it: &Changing<'_, 'a>, triple: Triple<'a>) -> Expr<'a> {
        let (x, claim) = (
            self.exprs,
            self.triple_clause(triple, "total_if", &it.values),
        );
        let mut ends = if self.is_total() || self.must_end() {
            self.ask_if_total(&format!("{}-ends", it.name), claim)
        } else {
            x.call("from_never", &[x.the("total")])
        };
        if !self.must_end() {
            let own = x.apply(x.the("relies"), &[x.unit()]);
            ends = x.given("total", x.field(own, "0"), ends);
        }
        x.constantly(x.function(&["relies"], ends))
    }

    /// Goals see the result, the account and the postcondition.
    pub(super) fn finish_triple(
        &mut self,
        it: &Changing<'_, 'a>,
        triple: Triple<'a>,
        variable: Variable<'a>,
        ty: &Type<'a>,
    ) -> Outcome<'a> {
        let (model, ensured) = self.assume_change();
        let entry = self.begin_entry(it.name);
        let value = self.add_unknown(entry, "result", ty, model);
        let after = self.add_account(entry, "account");

        let mut values = it.values.clone();
        values.push(value.typed);
        values.push(after);
        let claim = self.triple_clause(triple, "ensures", &values);
        self.add_ensured(entry, &[], claim, ensured);
        self.define(variable, ty, value);
        self.note_facts(entry, "range", variable, ty, value);
        Outcome {
            result: value.typed.term,
            after: after.term,
            ensured,
        }
    }
}
