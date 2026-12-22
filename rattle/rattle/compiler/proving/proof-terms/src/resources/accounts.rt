// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Calls of a function whose spec binds the thread's account, and such a function's own clauses.

use super::held::{Guard, Held, debt_list};
use super::locks::OwnAccount;
use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::bounds::Called;
use crate::callees::recursion::Reached;
use crate::certificate::known::Entry;
use crate::certificate::tables::CalleeRow;
use crate::certificate::wordings::states_no_panic;
use crate::handles::Variable;
use crate::items::Callable;
use crate::ownership::values::Typed;
use crate::resources::starred::Passed;
use crate::terms::expr::Expr;
use crate::terms::instances::Type;

/// A call that takes the ghost variable.
#[derive(Drop)]
pub(super) struct Changing<'c, 'a> {
    pub(super) called: &'c Called<'a>,
    pub(super) name: &'c str,
    pub(super) values: Vec<Typed<'a>>,
    pub(super) decoded: Vec<Expr<'a>>,
}

impl<'a> Builder<'a> {
    // The function's own triple

    pub(super) fn first_account(&self) -> Expr<'a> {
        let x = self.exprs;
        x.field(x.field(x.the("entry"), "generics"), "1")
    }

    pub(crate) fn enter_account(&mut self) {
        let (x, entry) = (self.exprs, self.begin_entry("account"));
        let term = self.add_part(entry, "", x.library("Account"), self.first_account());
        let path = x.on(x.call("starts_as_given", &[x.the("settling")]));

        self.state.debts.model = x.field(self.own_triple(), "first");
        self.state.debts.own = Some(OwnAccount {
            first: Typed::fixed(term),
            now: Typed { term, path },
        });
    }

    pub(crate) fn has_own_account(&self) -> bool {
        self.state.debts.own.is_some()
    }

    pub(crate) fn own_account_clause(
        &self,
        keyword: &str,
        arguments: &[Type<'a>],
        values: &[Typed<'a>],
    ) -> Option<Typed<'a>> {
        let own = self.state.debts.own?;
        if self.own.summary().releases() {
            return None;
        }
        let rule = self.rule_of(self.own, arguments, self.own_ghosts());
        let mut all = values.to_vec();
        if keyword == "ensures" {
            all.push(own.now);
        }
        Some(self.rule_clause(rule, keyword, own.first, self.state.this_call.typed, &all))
    }

    /// Goals show its parts as they are written.
    pub(super) fn rule_of(
        &self,
        function: Callable<'a>,
        arguments: &[Type<'a>],
        ghosts: Expr<'a>,
    ) -> Expr<'a> {
        let x = self.exprs;
        let rule = x.apply(self.cite_at(function, "rule", arguments), &[ghosts]);
        // A closure's rule has no text of its own.
        if self.plan.is_changing_closure(function.id()) {
            return rule;
        }

        let text = if function.summary().ghosts.is_empty() {
            self.cite_at(function, "triple-0-as-written", arguments)
        } else {
            x.apply(self.cite_at(function, "text", arguments), &[ghosts])
        };
        x.note_raised_from(x.field(rule, "requires"), x.field(text, "second"));
        x.note_raised_from(x.field(rule, "ensures"), x.field(text, "last"));
        rule
    }

    pub(super) fn rule_clause(
        &self,
        rule: Expr<'a>,
        keyword: &str,
        account: Typed<'a>,
        this_call: Typed<'a>,
        values: &[Typed<'a>],
    ) -> Typed<'a> {
        let mut all = if keyword == "allows" {
            vec![this_call]
        } else {
            vec![account, this_call]
        };
        all.extend_from_slice(values);
        Typed::apply(self.exprs, self.exprs.field(rule, keyword), &all)
    }

    pub(crate) fn changing_contract(&self, function: Callable<'a>) -> Expr<'a> {
        self.cite_function(function, "locking")
    }

    /// The checker's `ChangeSubject`. The function's `Subject` has the account as one more generic argument.
    pub(crate) fn change_subject(&self) -> Expr<'a> {
        let (x, subject) = (self.exprs, self.subject());
        let both = x.pair(x.the("plain"), x.library("any_account"));
        let without_account = |field: &str| x.function(
            &["plain"],
            x.apply(x.field(subject, field), &[both]),
        );
        x.value(&[
            ("uses", x.field(subject, "uses")),
            ("mir", x.field(subject, "mir")),
            ("contract", self.changing_contract(self.own)),
            ("terms", without_account("terms")),
        ])
    }

    // Callees

    /// Whether a call of it takes the ghost variable. Any other has to leave the account alone.
    pub(crate) fn changes_account(&self, callee: Callable<'a>) -> bool {
        let summary = callee.summary();
        if !summary.is_locking || summary.is_plain {
            return false;
        }
        self.binds_account()
            || self.takes_locks() && (summary.has_guard() || self.lock_passed().is_some())
    }

    /// Its `ChangingCallee`, or else its `CalleeMeaning`.
    pub(crate) fn locking_meaning(&mut self, called: &Called<'a>) -> Result<Expr<'a>, Unsupported> {
        let (x, summary) = (self.exprs, called.function.summary());
        let (reach, changes) = (
            self.reach_of(called.function)?,
            self.changes_account(called.function) || summary.is_releasing_drop(),
        );
        if matches!(reach, Reached::Cycle(_)) {
            return self.unsupported(
                "a cycle of calls through a function whose spec binds the thread's account",
            );
        }
        if !changes || !(summary.may_be_total || summary.has_guard()) {
            self.rule_out_debts();
        }

        self.check_unconditional(called)?;
        let generics = self.limited_generics(called);
        let generics = x.function(&["regions"], self.at_bound_lifetimes(generics));
        let needs = self.show_needs(called)?;
        let shown = x.function(
            &["regions", "during", "lasts", "outlive"],
            self.at_bound_lifetimes(needs),
        );
        self.place_hidden_bounds(called)?;

        let needs_no_debt = self.resources.lock_tables.needs_no_debt;
        if changes && summary.has_guard() && needs_no_debt {
            return self.unsupported(
                "these bounds, on a function whose spec binds the thread's account",
            );
        }

        let (contract, picked) = (self.changing_contract(called.function), self.picked(called));
        let (positions, roams) = (self.positions(called), self.may_roam(called.function));
        let (fixed, bounds) = (
            self.fixed_lifetimes(),
            x.list(&self.calling.described.bounds),
        );
        if !changes {
            let rule = if reach.is_lower() {
                "lower_unchanging"
            } else {
                "partial_unchanging"
            };
            let parts = [
                self.own_givens(),
                contract,
                generics,
                picked,
                positions,
                fixed,
                bounds,
                self.is_offered(called.function),
                roams,
                shown,
            ];
            return Ok(self.erased(x.call(rule, &parts), called));
        }

        let in_debt = if needs_no_debt {
            x.library("not_at_all")
        } else {
            x.call("to_end", &[self.at_any_account("under_locks", shown)])
        };
        Ok(x.value(&[
            ("contract", contract),
            ("generics", generics),
            (
                "ghost",
                x.function(&["regions", "before"], self.picked_here(called)),
            ),
            ("positions", positions),
            ("fixed", fixed),
            ("witness_bounds", bounds),
            ("used", self.is_offered(called.function)),
            ("roams", roams),
            ("bounds", self.at_any_account("while_free", shown)),
            ("in_debt", in_debt),
        ]))
    }

    pub(crate) fn call_under_locks(&self, callee: Callable<'a>, this_call: Typed<'a>) -> Typed<'a> {
        let tables = &self.resources.lock_tables;
        match (tables.this_call, tables.call_in_debt) {
            (Some(other), _) if callee.summary().is_locking => other,
            (_, Some((id, other))) if id == callee.id() => other,
            _ => this_call,
        }
    }

    // Calls that leave the account alone

    pub(crate) fn note_returned(&mut self, ty: &Type<'a>) {
        self.resources.lock_tables.returned = Some(self.decode(ty, self.exprs.the("model")));
    }

    /// Turns proofs of such a callee's plain `requires` and `total_if` into those that the checker wants.
    pub(crate) fn leaving_account_alone(
        &mut self,
        called: &Called<'a>,
        name: &str,
        values: &[Typed<'a>],
        required: Expr<'a>,
        ends: Expr<'a>,
    ) -> (Expr<'a>, Expr<'a>) {
        let (x, summary) = (self.exprs, called.function.summary());
        let Some(returned) = self.resources.lock_tables.returned.take() else {
            return (required, ends);
        };

        let (before, allowed) = (x.the("before"), x.the("allowed"));
        let (while_free, at_any) = if summary.acquires {
            let sides = [
                self.clause(called.function, "ensures", &called.arguments, values),
                self.debt_of(called, &[]),
            ];
            let claim = Typed::apply(x, x.library("OwesNothing"), &sides);
            let owes_nothing = self.ask(&format!("{name}-owes_nothing"), claim);

            let unowed = x.apply(owes_nothing, &[returned, x.field(x.the("says"), "0")]);
            let keeps = x.call("unowed_keeps", &[x.field(x.the("says"), "1"), unowed]);
            let alone = x.pair(x.unit(), x.function(&["model", "after", "says"], keeps));
            let limit = x.field(
                x.call("own_call", &[x.the("entry"), x.ends()]),
                "lock_limit",
            );
            (
                alone,
                x.pair(alone, x.call("ends_within", &[limit, allowed, ends])),
            )
        } else {
            let of_models = |kept: Expr<'a>| {
                x.pair(
                    x.field(kept, "requires"),
                    x.function(&["model"], x.apply(x.field(kept, "keeps"), &[returned])),
                )
            };
            let both = x.apply(ends, &[before, allowed]);
            (
                of_models(x.apply(required, &[before, allowed])),
                x.pair(of_models(x.field(both, "0")), x.field(both, "1")),
            )
        };

        let at_any = if self.is_total() {
            x.function(&["before", "allowed"], at_any)
        } else {
            ends
        };
        (x.function(&["before", "allowed"], while_free), at_any)
    }

    /// Its plain `ensures`, from the checker's.
    pub(crate) fn plainly_ensured(&self, callee: Callable<'a>, ensured: Expr<'a>) -> Expr<'a> {
        let x = self.exprs;
        if callee.summary().acquires {
            x.field(x.field(ensured, "1"), "0")
        } else {
            ensured
        }
    }

    // Calls that take the ghost variable

    pub(crate) fn call_changing<'c>(
        &mut self,
        target: (Variable<'a>, Type<'a>),
        called: &'c Called<'a>,
        row: CalleeRow<'a>,
        name: &'c str,
        operands: [Expr<'a>; 2],
        passed: &[Passed<'a>],
    ) -> Result<(), Unsupported> {
        let (x, (variable, ty)) = (self.exprs, target);
        let call = self.owing_step(variable, &ty, row);
        self.add_step(x.apply(call, &operands));
        self.name_this_poll();

        let (mut values, mut decoded) = (Vec::new(), Vec::new());
        for argument in passed {
            values.push(argument.value);
            decoded.push(argument.decoded);
        }
        let it = Changing {
            called,
            name,
            values,
            decoded,
        };
        let summary = called.function.summary();
        match self.state.debts.own {
            _ if summary.releases() => self.release_lock(&it, variable, &ty),
            Some(own) if summary.acquires => self.take_own_debt(&it, own.now, variable, &ty),
            Some(own) => self.change_own_account(&it, own.now, variable, &ty),
            None if summary.acquires => self.acquire(&it, variable, &ty),
            None => {
                let Some(lock) = self.release_by_call() else {
                    return self.unsupported(
                        "a call that changes the account, and is given no guard",
                    );
                };
                self.swap_debt(&it, &lock, variable, &ty)
            }
        }
        Ok(())
    }

    pub(super) fn debt_of(&self, called: &Called<'a>, values: &[Typed<'a>]) -> Typed<'a> {
        Typed::apply(
            self.exprs,
            self.cite_at(called.function, "debt", &called.arguments),
            values,
        )
    }

    /// The lock limit of a call that is made now.
    pub(super) fn limit_now(&self) -> Expr<'a> {
        let x = self.exprs;
        x.field(
            x.call(
                "call_under",
                &[self.own_givens(), self.state.debts.model, x.ends()],
            ),
            "lock_limit",
        )
    }

    /// That a call which takes or pays a debt does only what it may.
    pub(super) fn guard_allowed(
        &mut self,
        called: &Called<'a>,
        name: &str,
        values: &[Typed<'a>],
        decoded: &[Expr<'a>],
    ) -> Expr<'a> {
        let (x, summary) = (self.exprs, called.function.summary());
        if !self.bans_more() && states_no_panic(summary) {
            return self.by_panics(x.function(&["cause"], x.call("from_never", &[x.the("cause")])));
        }
        if !summary.is_releasing_drop() || self.may_always_panic() && !self.bans_more() {
            return self.call_allowed(called, name, values, decoded);
        }

        // A drop's `f-allows` is its plain contract's.
        let rule = self.cite_at(called.function, "triple-0", &called.arguments);
        let mut all = vec![self.guaranteed_call()];
        all.extend(values.iter().copied());
        let effects = Typed::apply(x, x.field(rule, "allows"), &all);
        if self.bans_more() {
            return self.ask_within_limit(name, effects);
        }

        let passes_panic = self.ask_passes_panic(name, self.panics(effects));
        self.by_panics(passes_panic)
    }

    pub(super) fn show_guard(
        &mut self,
        ends: Expr<'a>,
        allowed: Expr<'a>,
        held: &[Held<'a>],
        taken: Expr<'a>,
    ) {
        let (x, on_top) = (self.exprs, self.taken_on_top(held, taken));
        self.show(self.change_goals([x.unit(), x.unit(), ends, allowed], on_top));
    }

    pub(super) fn taken_on_top(&self, held: &[Held<'a>], taken: Expr<'a>) -> Expr<'a> {
        let x = self.exprs;
        let facts = [
            self.base_account(),
            debt_list(x, held),
            x.the("after"),
            taken,
        ];
        x.call("taken_on_top", &facts)
    }

    /// The checker's goals for any such call.
    pub(super) fn change_goals(&self, first: [Expr<'a>; 4], on_top: Expr<'a>) -> Expr<'a> {
        let (x, [may_owe, required, ends, allowed]) = (self.exprs, first);
        let on_top = x.function(&["entered", "model", "after", "says"], on_top);
        x.value(&[
            ("may_owe", may_owe),
            ("requires", x.function(&["entered"], required)),
            ("is_total", ends),
            ("allowed", allowed),
            ("on_top", on_top),
        ])
    }

    /// Moves on to the ghost variable's next model. Gives the result's, and what the callee says.
    pub(super) fn assume_change(&mut self) -> (Expr<'a>, Expr<'a>) {
        self.state.debts.model = self.assume("account");
        let (model, ensured) = (self.assume("returned"), self.assume("ensured"));
        self.state.debts.is_plain = Some(self.exprs.field(ensured, "2"));
        (model, self.exprs.field(ensured, "1"))
    }

    /// Gives goals a name for the account as it is now.
    pub(super) fn add_account(&mut self, entry: Entry<'a>, name: &str) -> Typed<'a> {
        let (ty, now) = (
            self.exprs.library("Account"),
            self.account_in(self.state.debts.model),
        );
        Typed::fixed(self.add_part(entry, name, ty, now))
    }

    /// A lock has to be below the newest one that has a level.
    fn lock_ends(&mut self, it: &Changing<'_, 'a>) -> Expr<'a> {
        let (x, relies) = (self.exprs, self.exprs.the("relies"));
        let held = debt_list(x, &self.state.debts.held);
        if self.holds_a_lock() {
            let sides = [self.guaranteed_call(), Typed::fixed(held)];
            self.resources.lock_tables.this_call = Some(Typed::apply(
                x,
                x.library("while_holding"),
                &sides,
            ));
            self.note_why_it_ends(relies);
        }

        let mut ends = self.call_ends(it.called, it.name, &it.values, &it.decoded);
        if !self.holds_a_lock() {
            let is_free = self.by_held("none_is_owed", x.unit());
            let own = x.apply(
                relies,
                &[x.call("none_listed", &[self.state.debts.model, is_free])],
            );
            ends = x.given(
                "total",
                x.field(own, "0"),
                x.given("within", x.field(own, "1"), ends),
            );
        }
        let debts = &self.state.debts;
        x.call(
            "lock_ends",
            &[
                self.own_givens(),
                x.ends(),
                held,
                debts.model,
                debts.taken,
                x.function(&["relies"], ends),
            ],
        )
    }

    fn acquire(&mut self, it: &Changing<'_, 'a>, variable: Variable<'a>, ty: &Type<'a>) {
        let (x, ends, limit) = (self.exprs, self.lock_ends(it), self.limit_now());
        let mut held = self.state.debts.held.clone();
        let before = self.account_in(self.state.debts.model);
        let also_taken = x.call(
            "also_taken",
            &[
                self.base_account(),
                debt_list(x, &held),
                before,
                self.state.debts.taken,
            ],
        );

        let guard = Guard {
            ty: self.value_type(ty),
            reader: self.debt_of(it.called, &[]).term,
        };
        let debt = guard.debt_in(x, self.decode(ty, x.the("model")));
        held.push(Held::new(it.name, guard, debt, variable));
        let allowed = self.guard_allowed(it.called, it.name, &it.values, &it.decoded);
        self.show_guard(
            ends,
            allowed,
            &held,
            x.apply(
                also_taken,
                &[debt, x.the("after"), x.field(x.the("says"), "1")],
            ),
        );

        let (model, ensured) = self.assume_change();
        let entry = self.begin_entry(it.name);
        let value = self.add_unknown(entry, "result", ty, model);
        self.note_acquired(entry, it, value.typed, limit, x.field(ensured, "0"));

        let (debt, after) = (
            guard.debt_in(x, value.typed.term),
            self.account_in(self.state.debts.model),
        );
        self.state
            .debts
            .held
            .push(Held::new(it.name, guard, debt, variable));
        self.state.debts.taken = x.apply(also_taken, &[debt, after, x.field(ensured, "1")]);
        self.define(variable, ty, value);
        self.note_facts(entry, "range", variable, ty, value);
    }

    /// The plain `ensures` of a callee that is `acquiring`, at the lock limit that it was called with.
    pub(super) fn note_acquired(
        &mut self,
        entry: Entry<'a>,
        it: &Changing<'_, 'a>,
        returned: Typed<'a>,
        limit: Expr<'a>,
        ensured: Expr<'a>,
    ) {
        let limit = self.add_part(entry, "lock_limit", self.exprs.library("Natural"), limit);
        self.resources.lock_tables.this_call = Some(self.call_at_limit(limit));

        let mut values = it.values.clone();
        values.push(returned);
        let claim = self.clause(it.called.function, "ensures", &it.called.arguments, &values);
        let names = &it.called.function.clauses().ensures_fields;
        self.add_ensured(entry, names, claim, ensured);
    }

    fn release_lock(&mut self, it: &Changing<'_, 'a>, variable: Variable<'a>, ty: &Type<'a>) {
        let (entry, model) = match self.state.debts.own {
            Some(own) => self.pay_own_debt(own.now, it.called, it.name, &it.values, &it.decoded),
            None => {
                let model = match self.release_by_call() {
                    Some(lock) => self.show_unlock(
                        lock,
                        it.called,
                        it.name,
                        &it.values,
                        &it.decoded,
                    ),
                    None => self.show_unowed_release(it),
                };
                (self.begin_entry(it.name), model)
            }
        };

        let value = self.add_unknown(entry, "result", ty, model);
        self.define(variable, ty, value);
        self.note_facts(entry, "range", variable, ty, value);
    }
}
