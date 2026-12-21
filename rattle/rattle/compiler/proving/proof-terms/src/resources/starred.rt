// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Calls of functions with starred clauses. For a call `NAME` in `f`:
//!
//! | Definition | What it is |
//! |---|---|
//! | `f-NAME*-rest` | From `Invariants.antt`: what `f` holds afterwards, at a model of the author's choice. |
//! | `NAME*-ensures` | A given: what is then known of that model and the result. |
//! | `f-NAME*-goal` | What `proofs/` exports as `f-NAME*`: the exchange for the callee's clauses. |
//!
//! A call inside another statement gives back what it found, so it has no `-rest`. If it has no
//! `requires*` either, its `-ensures` is optional, and so is given apart.

use crate::Role;
use crate::builder::Builder;
use crate::callees::bounds::Called;
use crate::certificate::known::Entry;
use crate::certificate::tables::CalleeRow;
use crate::handles::Variable;
use crate::ownership::values::{Typed, Value, listed_at};
use crate::terms::expr::{Braces, Expr, Hole, Node, count};
use crate::terms::instances::Type;

#[derive(Clone, Copy)]
pub(crate) struct StarredStep<'a> {
    /// In the table of callees.
    number: Hole,
    info: Expr<'a>,
    callee: Expr<'a>,
    is_nested: bool,
}

/// What is known just after the step.
#[derive(Clone, Copy)]
pub(crate) struct Outcome<'a> {
    known: Expr<'a>,
    rest: Expr<'a>,
    learned: Expr<'a>,
    /// The proof of the callee's plain `ensures`.
    pub(crate) ensured: Expr<'a>,
    pub(crate) entry: Entry<'a>,
    pub(crate) value: Value<'a>,
}

#[derive(Clone, Drop)]
struct StarredCall<'a> {
    name: String,
    /// The innermost opening around it.
    site: Option<usize>,
    step: StarredStep<'a>,
    known: Expr<'a>,
    learned: Expr<'a>,
}

#[derive(Default, Drop)]
pub(crate) struct StarredCalls<'a> {
    all: Vec<StarredCall<'a>>,
    /// The type that "rest" starts with, unless the function is given one.
    empty_rest: Option<Hole>,
}

impl<'a> StarredCalls<'a> {
    pub(crate) fn names(&self) -> Vec<String> {
        self.all.iter().map(|it| it.name.clone()).collect()
    }
}

/// One of a call's arguments.
#[derive(Clone, Drop)]
pub(crate) struct Passed<'a> {
    pub(crate) ty: Type<'a>,
    pub(crate) model: Expr<'a>,
    pub(crate) value: Typed<'a>,
    pub(crate) decoded: Expr<'a>,
}

impl<'a> Builder<'a> {
    pub(crate) fn has_rest(&self) -> bool {
        self.resources.hands.current_rest.is_some()
    }

    /// Whether it may own anything.
    pub(crate) fn holds_a_rest(&self) -> bool {
        self.resources.hands.current_rest != self.resources.starred_calls.empty_rest
    }

    /// It replaces any earlier one.
    pub(crate) fn start_rest(&mut self) {
        let (x, kept) = (self.exprs, self.keep_all());
        let rest = match self.resources.starred_calls.empty_rest {
            Some(it) => it,
            None => self.add_rest(x.library("no_rest")),
        };
        self.resources.starred_calls.empty_rest = Some(rest);
        self.resources.hands.current_rest = Some(rest);
        self.state.rest_model = None;

        let steps = x.call("making_first_rest", &[x.field(x.the("handed"), "token")]);
        let number = self.add_generated_hand(
            x.call("first_rest", &[self.rest_variable(), x.at(rest), kept]),
            x.library("no_clauses"),
            x.value(&[("same_locals", x.refl()), ("steps", steps)]),
        );
        self.step("by_hand", &[number, x.list(&[])]);
        self.show(x.unit());
        self.assume("handed");
        self.assume("ensured");
    }

    /// `operands` are the step's regions and arguments.
    pub(crate) fn call_starred(
        &mut self,
        returned: (Variable<'a>, Type<'a>),
        called: &Called<'a>,
        row: CalleeRow<'a>,
        name: &str,
        operands: [Expr<'a>; 2],
        passed: &[Passed<'a>],
        before: Hole,
    ) {
        let (x, (variable, ty)) = (self.exprs, returned);
        let callee = x.call(
            "starred_by_name",
            &[self.own_givens(), row.meaning, x.refl()],
        );
        let step = self.starred_step(variable, &ty, (row.info, callee), name, operands, before);

        let mut values: Vec<Typed<'a>> = passed.iter().map(|it| it.value).collect();
        let decoded: Vec<Expr<'a>> = passed.iter().map(|it| it.decoded).collect();
        let goals = self.call_goals(called, name, &values, &decoded);

        let outcome = self.show_starred(goals, name, passed, &ty);
        if called.function.clauses().has_ensures {
            values.push(outcome.value.typed);
            let claim = self.clause(called.function, "ensures", &called.arguments, &values);
            let names = &called.function.clauses().ensures_fields;
            self.add_ensured(outcome.entry, names, claim, outcome.ensured);
        }

        let takes = called.function.summary().has_starred_requires;
        self.finish_starred((variable, ty), step, outcome, name, passed, takes);
    }

    /// Adds the step. `callee` is the checker's `StarredCallee`.
    pub(crate) fn starred_step(
        &mut self,
        variable: Variable<'a>,
        ty: &Type<'a>,
        (info, callee): (Expr<'a>, Expr<'a>),
        name: &str,
        operands: [Expr<'a>; 2],
        before: Hole,
    ) -> StarredStep<'a> {
        let x = self.exprs;
        let (number, is_nested, mut after) = (x.hole(), self.is_nested(self.walk.point), before);
        if !is_nested {
            let formula = self.rest_after_call(&format!("{name}*"));
            after = self.change_rest(formula);
        }

        let kind = self.kind(ty);
        if self.is_mut(self.function.places().of(variable)) {
            self.discard(variable);
        }
        self.step(
            "call_with",
            &[
                self.rest_variable(),
                self.local(variable),
                kind,
                x.at(number),
                operands[0],
                operands[1],
            ],
        );

        StarredStep {
            number,
            info: x.call("exchanging", &[x.at(before), x.at(after), info]),
            callee,
            is_nested,
        }
    }

    /// Proves the step's goals, and names what it gives.
    pub(crate) fn show_starred(
        &mut self,
        goals: Expr<'a>,
        name: &str,
        passed: &[Passed<'a>],
        ty: &Type<'a>,
    ) -> Outcome<'a> {
        let (x, (known, is_known)) = (self.exprs, self.known_at_call(passed));
        self.show(x.pair(goals, is_known));

        let (rest, model, both, entry) = (
            self.assume("rest"),
            self.assume("returned"),
            self.assume("ensured"),
            self.begin_entry(name),
        );
        Outcome {
            known,
            rest,
            ensured: x.field(both, "0"),
            learned: x.field(both, "1"),
            entry,
            value: self.add_unknown(entry, "result", ty, model),
        }
    }

    /// `takes` says whether the callee has a `requires*`.
    pub(crate) fn finish_starred(
        &mut self,
        (variable, ty): (Variable<'a>, Type<'a>),
        step: StarredStep<'a>,
        outcome: Outcome<'a>,
        name: &str,
        passed: &[Passed<'a>],
        takes: bool,
    ) {
        let (x, starred, entry) = (self.exprs, format!("{name}*"), outcome.entry);
        let rest = Typed::fixed(self.add_part(entry, "rest", x.library("Model"), outcome.rest));
        let (learned, claim) = self.declare_learned(
            &starred,
            takes,
            step.is_nested,
            passed,
            rest,
            (ty.clone(), outcome.value.typed),
        );
        self.add_fact(entry, "ensures*", claim, x.field(outcome.learned, "0"));
        self.state.rest_model = match self.state.rest_model {
            _ if !step.is_nested => Some(rest),
            Some(old) => Some(self.after_equation(x.lowered(x.field(outcome.learned, "1")), old)),
            None => None,
        };

        let site = self.openings.here();
        self.resources.starred_calls.all.push(StarredCall {
            site,
            name: starred,
            step,
            known: outcome.known,
            learned,
        });
        self.define(variable, &ty, outcome.value);
        self.note_facts(entry, "range", variable, &ty, outcome.value);
    }

    /// A goal's record, with equations that tie the call's models to it. Gives its proof too.
    fn known_at_call(&mut self, passed: &[Passed<'a>]) -> (Expr<'a>, Expr<'a>) {
        let (x, record, mut ties, mut proofs) = (
            self.exprs,
            self.record_now(),
            Vec::new(),
            Vec::new(),
        );
        if let Some(rest) = self.state.rest_model {
            ties.push((
                x.common("rest"),
                x.call("Equal", &[x.library("Model"), x.the("old"), rest.term]),
            ));
            proofs.push((x.common("rest"), x.along(rest.path)));
        }
        for parameter in &self.state.parameters {
            let it = parameter.original;
            let field = x.common(&format!("args-{}", self.parameter_name(parameter.variable)));
            ties.push((field, x.call("Equal", &[it.ty, it.decoded, it.typed.term])));
            proofs.push((field, x.along(it.typed.path)));
        }
        for (index, it) in passed.iter().enumerate() {
            let (field, ty) = (
                x.common(&format!("argument-{index}")),
                self.at_static(&it.ty),
            );
            let decoded = self.decode(&ty, listed_at(x, x.the("passed-models"), count(index)));
            ties.push((
                field,
                x.call("Equal", &[self.value_type(&ty), decoded, it.value.term]),
            ));
            proofs.push((field, x.along(it.value.path)));

            // A starred clause reads a value before any last value is known, so equal values aren't enough.
            if let Some((parameter, proof)) = self.as_parameter(it.model) {
                let (tie, model) = (
                    x.common(&format!("argument-{index}-model")),
                    listed_at(x, x.the("passed-models"), count(index)),
                );
                ties.push((
                    tie,
                    x.call("Equal", &[x.library("Model"), model, parameter]),
                ));
                proofs.push((tie, proof));
            }
        }

        let known = x.call(
            "Tied",
            &[
                record.ty,
                x.function(&["before"], x.record(Braces::Product, &ties)),
            ],
        );
        (
            x.function(&["ends", "old", "passed-models"], known),
            x.pair(self.witness(&record), x.record(Braces::Value, &proofs)),
        )
    }

    /// Gives it over the call's models, and then as a claim here.
    fn declare_learned(
        &mut self,
        name: &str,
        takes: bool,
        is_nested: bool,
        passed: &[Passed<'a>],
        rest: Typed<'a>,
        returned: (Type<'a>, Typed<'a>),
    ) -> (Expr<'a>, Typed<'a>) {
        let (x, mut all) = (
            self.exprs,
            vec![(
                String::from("result"),
                returned.0,
                returned.1,
                self.exprs.the("result")
            )],
        );
        for (index, it) in passed.iter().enumerate() {
            all.push((
                format!("argument-{index}"),
                it.ty.clone(),
                it.value,
                listed_at(x, x.the("passed-models"), count(index)),
            ));
        }

        let mut fields = vec![(x.fresh("rest"), x.library("Model"))];
        let (mut here, mut decoded) = (
            vec![(String::from("rest"), rest)],
            vec![(String::from("rest"), Typed::fixed(x.the("new")))],
        );
        for (field, ty, value, model) in &all {
            let ty = self.at_static(ty);
            fields.push((x.fresh(field), self.value_type(&ty)));
            here.push((field.clone(), *value));
            decoded.push((field.clone(), Typed::fixed(self.decode(&ty, *model))));
        }

        let (part, claims) = (format!("{name}-ensures"), x.add(Node::OwnUniverse));
        let given = if is_nested && !takes {
            self.declare_given_apart(&part, &fields, claims)
        } else {
            self.declare_given(&part, &fields, claims)
        };
        let is_kept = if is_nested {
            x.raised(x.call("Equal", &[x.library("Model"), x.the("new"), x.the("old")]))
        } else {
            x.library("Trivial")
        };
        let learned = x.call(
            "Both",
            &[x.apply(given, &[Typed::record(x, &decoded).term]), is_kept],
        );
        (
            x.function(&["ends", "old", "passed-models", "new", "result"], learned),
            Typed::apply(x, given, &[Typed::record(x, &here)]),
        )
    }

    pub(crate) fn restate_rest(&mut self, ties: &mut Vec<Expr<'a>>) {
        if let Some(Typed { term, .. }) = self.state.rest_model {
            let (x, actual) = (
                self.exprs,
                self.exprs
                    .apply(self.exprs.the("models"), &[self.rest_variable()]),
            );
            self.state.rest_model = Some(Typed {
                term,
                path: x.on(crate::certificate::cuts::tie(
                    x,
                    x.library("Model"),
                    actual,
                    term,
                    ties,
                )),
            });
        }
    }

    // The certificate

    /// Those in this scope, and not in an opening inside it.
    fn own_starred(&self) -> Vec<StarredCall<'a>> {
        let mut found = Vec::new();
        for it in &self.resources.starred_calls.all {
            if it.site == self.openings.here() {
                found.push(it.clone());
            }
        }
        found
    }

    pub(crate) fn starred_calls_here(&self) -> Vec<Expr<'a>> {
        let mut calls = Vec::new();
        for it in &self.own_starred() {
            calls.push(self.cite_inner(&format!("{}-call", it.name)));
        }
        calls
    }

    pub(crate) fn add_starred_rows(&self, callee_infos: &mut Vec<Expr<'a>>) {
        let x = self.exprs;
        for call in &self.own_starred() {
            x.fill(call.step.number, x.number(count(callee_infos.len())));
            callee_infos.push(call.step.info);
        }
    }

    /// Gives each one's `StarredCall`.
    pub(crate) fn declare_starred_calls(&mut self) -> Vec<Expr<'a>> {
        let (x, mut calls) = (self.exprs, Vec::new());
        for it in &self.own_starred() {
            let call = x.apply(
                it.step.callee,
                &[x.at(it.step.number), it.known, it.learned],
            );
            let call = self.declare_inner(
                &format!("{}-call", it.name),
                Role::Abbreviation,
                x.call("StarredCall", &[self.own_givens()]),
                call,
            );
            calls.push(call);
        }
        calls
    }

    pub(crate) fn declare_starred_goals(&mut self, scene: Expr<'a>) {
        let x = self.exprs;
        for it in &self.own_starred() {
            let call = self.cite_inner(&format!("{}-call", it.name));
            self.declare_hand_goal(&it.name, x.call("StarredGoal", &[scene, call]));
        }
    }

    /// The checker's `StarredProofs`.
    pub(crate) fn starred_proofs(&self) -> Expr<'a> {
        let (x, mut proofs) = (self.exprs, Vec::new());
        for it in &self.own_starred() {
            proofs.push(x.pair(
                x.constantly(x.constantly(x.refl())),
                self.hand_proof(&it.name),
            ));
        }
        x.nested(&proofs, x.unit())
    }

    pub(crate) fn starred_certificate(&self, plain: Expr<'a>) -> Option<Expr<'a>> {
        let (x, calls) = (self.exprs, self.starred_calls_here());
        if calls.is_empty() {
            None
        } else {
            Some(x.value(&[
                ("calls", x.list(&calls)),
                ("plain", plain),
                ("proofs", self.starred_proofs()),
            ]))
        }
    }
}
