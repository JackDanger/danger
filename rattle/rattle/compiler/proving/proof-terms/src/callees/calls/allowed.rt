// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! That a call meets its callee's `requires`, ends if it has to, and does only what it may.

use crate::builder::Builder;
use crate::callees::bounds::Called;
use crate::callees::generic::owner_of_generic;
use crate::callees::recursion::Reached;
use crate::futures::reads_poll;
use crate::ownership::values::Typed;
use crate::terms::expr::Expr;

impl<'a> Builder<'a> {
    pub(super) fn show_call(
        &mut self,
        called: &Called<'a>,
        name: &str,
        values: &[Typed<'a>],
        decoded: &[Expr<'a>],
    ) {
        if self.must_end() {
            self.note_this_poll();
        }
        self.enter_under_locks(called.function);
        let goals = self.call_goals(called, name, values, decoded);
        self.show_with_debts(name, goals);
    }

    pub(crate) fn call_goals(
        &mut self,
        called: &Called<'a>,
        name: &str,
        values: &[Typed<'a>],
        decoded: &[Expr<'a>],
    ) -> Expr<'a> {
        if sees_poll(called) {
            self.name_this_poll();
        }
        let claim = self.clause(called.function, "requires", &called.arguments, values);
        let required = if called.function.clauses().has_requires
            && !self.closure_lacks(called.function, "requires")
        {
            match self.unconditional_call(called, decoded) {
                Some(proof) => self.exprs.convert(claim.term, proof, true),
                None if let Some(proof) = self.required_by_path(claim) => proof,
                None if let Some(proof) = self.split_fits(called, values, claim) => proof,
                None if self.is_inherited() => self.same_requirement(claim),
                None => self.ask_requires(called, &format!("{name}-requires"), claim, values),
            }
        } else {
            self.exprs.convert(claim.term, self.exprs.unit(), true)
        };
        self.allowed_goals(called, name, values, decoded, required)
    }

    /// Proves a call's goals, given a proof of its `requires`.
    pub(crate) fn show_allowed(
        &mut self,
        called: &Called<'a>,
        name: &str,
        values: &[Typed<'a>],
        decoded: &[Expr<'a>],
        required: Expr<'a>,
    ) {
        if sees_poll(called) {
            self.note_this_poll();
        }
        let goals = self.allowed_goals(called, name, values, decoded, required);
        self.show_with_debts(name, goals);
    }

    fn allowed_goals(
        &mut self,
        called: &Called<'a>,
        name: &str,
        values: &[Typed<'a>],
        decoded: &[Expr<'a>],
        required: Expr<'a>,
    ) -> Expr<'a> {
        if !self.must_end() && !sees_poll(called) {
            self.note_this_poll();
        }
        let (ends, allowed) = match self.promised_guarantees(called, name, values) {
            Some(both) => both,
            None if statements::is_supplied(called.function.declared) => {
                (self.exprs.unit(), self.nothing_done())
            }
            None => (
                self.call_ends(called, name, values, decoded),
                self.call_allowed(called, name, values, decoded),
            ),
        };
        self.guaranteed_goals(called, name, values, [required, ends, allowed])
    }

    /// From proofs of its `requires`, that it ends if it has to, and that it is allowed.
    pub(super) fn guaranteed_goals(
        &mut self,
        called: &Called<'a>,
        name: &str,
        values: &[Typed<'a>],
        proofs: [Expr<'a>; 3],
    ) -> Expr<'a> {
        let (x, required, ends, allowed) = (self.exprs, proofs[0], proofs[1], proofs[2]);
        let reach = if statements::is_counted(self.plan.summaries(), called.function.declared)
            && self.is_total()
        {
            Ok(Reached::Lower)
        } else if owner_of_generic(called.function.declared).is_some() {
            Ok(Reached::Partial)
        } else {
            self.reach_of(called.function)
        };
        let smaller = match reach {
            Ok(Reached::Partial) => x.call(
                "from_never",
                &[if self.is_total() {
                    ends
                } else {
                    x.the("total")
                }],
            ),
            Ok(Reached::Cycle(planned)) => self.ask_smaller(called, planned, name, values),
            _ => x.unit(),
        };
        let smaller = self.and_alive(name, smaller);
        let (required, ends) = self.leaving_account_alone(called, name, values, required, ends);
        x.value(&[
            ("requires", required),
            ("is_total", x.function(&["total", "within"], ends)),
            ("allowed", allowed),
            ("smaller", x.function(&["total"], smaller)),
        ])
    }

    /// Whether the function may ban more than panics. Then each call owes all of `DoesNoMore`.
    pub(crate) fn has_limit(&self) -> bool {
        self.own.summary().has_limit
    }

    /// The same, for a call that nothing derives from an allowance.
    pub(crate) fn bans_more(&self) -> bool {
        self.has_limit() || self.has_allowance()
    }

    pub(crate) fn ask_within_limit(&mut self, name: &str, effects: Typed<'a>) -> Expr<'a> {
        let (x, sides) = (self.exprs, [effects, self.own_clause("allows", None)]);
        self.ask(
            &format!("{name}-allowed"),
            Typed::apply(x, x.library("DoesNoMore"), &sides),
        )
    }

    /// These three prove `DoesNoMore`. This one is for a caller with plain clauses.
    pub(crate) fn by_panics(&self, passes_panic: Expr<'a>) -> Expr<'a> {
        let x = self.exprs;
        x.call(
            "by_panics",
            &[
                x.refl(),
                self.passed_panic(passes_panic),
                x.library("bans_at_most_panics"),
            ],
        )
    }

    pub(crate) fn anything_allowed(&self) -> Expr<'a> {
        self.for_each_operation(self.exprs.unit())
    }

    pub(crate) fn nothing_done(&self) -> Expr<'a> {
        let x = self.exprs;
        self.for_each_operation(x.call("from_never", &[x.the("does")]))
    }

    pub(crate) fn for_each_operation(&self, allowed: Expr<'a>) -> Expr<'a> {
        self.exprs
            .function(&["operation", "bannable", "does"], allowed)
    }

    pub(crate) fn call_ends(
        &mut self,
        called: &Called<'a>,
        name: &str,
        values: &[Typed<'a>],
        decoded: &[Expr<'a>],
    ) -> Expr<'a> {
        let x = self.exprs;
        if !self.is_total() && !self.must_end() {
            return x.call("from_never", &[x.the("total")]);
        }
        if let Some(proof) = self.field_ends(called, name, values, decoded) {
            return proof;
        }
        if !self.keeps_marks_too()
            && let Some(proof) = self.always_ends(called, decoded)
        {
            return proof;
        }
        self.note_endless(name);
        if let Some(proof) = self.ends_by_named_bounds(called, name, values, decoded) {
            return proof;
        }
        self.ask_ends(called, name, values)
    }

    pub(crate) fn call_allowed(
        &mut self,
        called: &Called<'a>,
        name: &str,
        values: &[Typed<'a>],
        decoded: &[Expr<'a>],
    ) -> Expr<'a> {
        let x = self.exprs;
        if self.has_limit() && self.own.calls_default() {
            return self.for_each_operation(x.the("does"));
        }
        let is_limited = self.has_limit() || statements::is_supplied(self.own.declared);
        if is_limited && statements::does_nothing(called.function.summary()) {
            return self.for_each_operation(x.call("from_no_effects", &[x.the("does")]));
        }
        if is_limited {
            let effects = self.clause(called.function, "allows", &called.arguments, values);
            return self.ask_within_limit(name, effects);
        }
        if self.has_allowance() {
            let passes_panic = self.call_panics(called, name, values, decoded);
            return self.by_allowance(called, name, values, decoded, passes_panic);
        }
        if self.may_always_panic() {
            return self.anything_allowed();
        }
        let passes_panic = self.call_panics(called, name, values, decoded);
        self.by_panics(passes_panic)
    }

    /// That the function may panic if its callee may.
    fn call_panics(
        &mut self,
        called: &Called<'a>,
        name: &str,
        values: &[Typed<'a>],
        decoded: &[Expr<'a>],
    ) -> Expr<'a> {
        let x = self.exprs;
        if self.may_always_panic() {
            return x.constantly(x.unit());
        }

        let is_apart = crate::certificate::plain::limits_panics_apart(called.function.summary());
        let given = if is_apart {
            x.field(x.the("cause"), "1")
        } else {
            x.the("cause")
        };
        let by_marks = self.passes_panic(called, decoded, given);
        if let Some(proof) = self
            .field_panics(called, name, values, by_marks)
            .or(by_marks)
        {
            return x.function(&["cause"], proof);
        }
        self.note_panicking(name);
        let cause = self.clause(called.function, "panics_only_if", &called.arguments, values);
        let passes_panic = match self.panics_by_named_bounds(called, name, values, decoded, cause) {
            Some(proof) => proof,
            None => self.ask_passes_panic(name, cause),
        };
        if is_apart {
            return x.call("beside_limit", &[passes_panic]);
        }
        passes_panic
    }

    pub(crate) fn ask_passes_panic(&mut self, name: &str, cause: Typed<'a>) -> Expr<'a> {
        let (x, sides) = (self.exprs, [cause, self.own_clause("panics_only_if", None)]);
        self.ask(
            &format!("{name}-allowed"),
            Typed::apply(x, x.library("Entails"), &sides),
        )
    }

    /// When these effects have a panic.
    pub(crate) fn panics(&self, effects: Typed<'a>) -> Typed<'a> {
        Typed::apply(self.exprs, self.exprs.library("Panics"), &[effects])
    }

    /// Whether the function only calls one with the same clauses: its trait's default, a real type's method,
    /// or the function that its closure is the path of.
    pub(crate) fn is_inherited(&self) -> bool {
        self.own.calls_default() || self.is_forwarder()
    }

    /// In such a function, what that call ensured. A derived `Clone` passes work in bulk on in the same way.
    pub(crate) fn ensured_by_default(&self) -> Option<Expr<'a>> {
        if !self.is_inherited() {
            return None;
        }
        let x = self.exprs;
        for entry in self.state.entries() {
            let parts = self.asked.parts.of(entry);
            if let Some(ensured) = parts
                .iter()
                .find(|part| part.binder.name == x.word("ensures"))
            {
                return Some(self.at_level(self.own, "ensures", self.ensured_by_path(ensured.term)));
            }
        }
        None
    }

    pub(crate) fn may_always_panic(&self) -> bool {
        let summary = self.own.summary();
        let says_nothing = !summary.never_panics && !summary.has_guarantees && !self.has_limit();
        says_nothing && (!self.is_total() || self.own.calls_default())
    }
}

fn sees_poll(called: &Called<'_>) -> bool {
    let summary = called.function.summary();
    reads_poll(summary, "requires") || reads_poll(summary, "ensures")
}
