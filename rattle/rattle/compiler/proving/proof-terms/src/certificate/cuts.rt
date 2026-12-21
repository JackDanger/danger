// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cuts, where one lemma ends and the next says what is known.
//!
//! That is a goal's record, and equations that tie the variables' models to its fields. So no lemma
//! grows with the function.

use crate::Role;
use crate::builder::{Builder, Holes, SinceCut, State};
use crate::certificate::entry::Original;
use crate::certificate::known::Record;
use crate::ownership::values::{KnownVariant, Typed, Value, field_model};
use crate::terms::expr::{Braces, Expr, Exprs, Hole, Node, count};
use limits::STEPS_PER_LEMMA;
use std::sync::Arc;

/// A lemma also ends after this many changes to parts of variables. Each can double antt's work on the
/// lemma, since the variable's new model names its old one twice.
const CHANGES_PER_LEMMA: u32 = STEPS_PER_LEMMA / 2;

/// A lemma's cost doubles with each call in it, and a drop is a call that takes no steps to set up.
const EXTRA_STEPS_PER_DROP: u32 = 3;

/// What follows a cut.
#[derive(Clone, Copy)]
pub(crate) struct AfterCut<'a> {
    pub(crate) steps: Expr<'a>,
    pub(crate) lemma: Expr<'a>,
}

/// Where a lemma starts.
#[derive(Clone, Copy)]
pub(crate) struct Label {
    pub(crate) number: u32,
    /// Its row in the table of cuts.
    cut: Hole,
}

pub(crate) fn ties_record<'a>(x: &'a Exprs, braces: Braces, ties: &[Expr<'a>]) -> Expr<'a> {
    let mut fields = Vec::new();
    for (position, it) in ties.iter().enumerate() {
        fields.push((x.common(&format!("tie-{position}")), *it));
    }
    x.record(braces, &fields)
}

/// Adds an equation to a cut, and gives its proof in the lemma that starts there.
pub(crate) fn tie<'a>(
    x: &'a Exprs,
    ty: Expr<'a>,
    left: Expr<'a>,
    right: Expr<'a>,
    ties: &mut Vec<Expr<'a>>,
) -> Expr<'a> {
    carry(x, x.call("Equal", &[ty, left, right]), ties)
}

/// The same for any fact that goals don't see.
pub(crate) fn carry<'a>(x: &'a Exprs, claim: Expr<'a>, ties: &mut Vec<Expr<'a>>) -> Expr<'a> {
    let number = x.next_tie();
    let name = format!("tie-{}", number.map_or(ties.len(), |it| it as usize));
    let proof = x.field(x.field(x.the("known"), "1"), &name);
    ties.push(match number {
        Some(_) => x.pair(proof, claim),
        None => claim,
    });
    proof
}

fn tie_original<'a>(x: &'a Exprs, it: &mut Original<'a>, ties: &mut Vec<Expr<'a>>) {
    it.typed.path = x.on(tie(x, it.ty, it.decoded, it.typed.term, ties));
}

impl<'a> Builder<'a> {
    pub(crate) fn new_label(&mut self) -> Label {
        let (number, cut) = (count(self.cuts.len()), self.exprs.hole());
        self.cuts.push(cut);
        Label { number, cut }
    }

    /// Makes the state one that a lemma can start from, and gives its cut's `Known`. Terms of goals stay
    /// as they are, and all else comes from the lemma's parameters.
    pub(crate) fn restate(&mut self, record: &Arc<Record<'a>>) -> Expr<'a> {
        let (x, mut ties) = (self.exprs, Vec::new());
        let bundled = Arc::new(self.tie_variables(record, &mut ties));
        self.state.since_cut = SinceCut {
            record: Some(record.clone()),
            bundled: bundled.clone(),
            bound: Vec::new(),
            ties: self.ties.cut_count(),
            step_count: 0,
            change_count: 0,
            ruled_out: None,
        };
        self.restate_passed(&mut ties);
        if let Some(Typed { term, .. }) = self.state.machine {
            self.state.machine = Some(Typed {
                term,
                path: x.on(tie(
                    x,
                    x.library("Target"),
                    x.field(x.the("declarations"), "target"),
                    term,
                    &mut ties,
                )),
            });
        }

        let measures = std::mem::take(&mut self.state.measures);
        for position in 0..measures.len() {
            let mut measure = measures[position];
            if let Some(it) = &mut measure {
                let depth = count(measures.len() - position - 1);
                let sizes = x.call("outer_sizes", &[x.number(depth), x.the("sizes")]);
                it.is_size = carry(x, self.turn_claim(*it, sizes), &mut ties);
            }
            self.state.measures.push(measure);
        }
        tie_original(x, &mut self.state.this_call, &mut ties);
        for parameter in &mut self.state.parameters {
            tie_original(x, &mut parameter.original, &mut ties);
        }

        let mut variables = self.state.variables.clone();
        for it in &mut variables {
            let model = x.apply(x.the("models"), &[self.local(it.variable)]);
            let typed = match bundled.value_of(it.variable) {
                Some(tied) => tied,
                None => Typed::fixed(self.decode(&it.ty, model)),
            };
            it.value = Value { model, typed };
        }
        self.state.variables = variables;
        self.restate_matched(&mut ties);

        let (mut variants, mut flags) = (self.state.variants.clone(), self.state.flags.clone());
        for known in &mut variants {
            self.restate_variant(known, &mut ties);
        }
        for (flag, value) in &mut flags {
            let decoded = self.decode_flag(x.apply(x.the("models"), &[flag.local]));
            value.path = x.on(tie(x, x.library("Boolean"), decoded, value.term, &mut ties));
        }
        self.state.variants = variants;
        self.state.flags = flags;

        self.restate_tags(&mut ties);
        self.restate_leftovers(&mut ties);
        self.restate_retested(&mut ties);
        self.restate_io(&mut ties);
        self.restate_debts(&mut ties);
        self.restate_rest(&mut ties);

        let ties = if self.ties.keeps_all {
            ties_record(x, Braces::Product, &ties)
        } else {
            self.ties.add_cut(x, &ties)
        };
        let ties = x.function(&["before"], ties);
        let known = if self.ties.keeps_all {
            record.ty
        } else {
            let nothing = x.library("Trivial");
            self.ties.add_record(x, record.number, record.ty, nothing)
        };
        x.function(&["sizes", "ends", "models"], x.call("Tied", &[known, ties]))
    }

    fn restate_variant(&mut self, known: &mut KnownVariant<'a>, ties: &mut Vec<Expr<'a>>) {
        let x = self.exprs;
        let (ty, model) = (self.type_of(known.place), self.value_at(known.place).model);
        if self.variant_count(known.place) > 1 {
            known.proof = tie(
                x,
                x.library("Natural"),
                x.call("variant_number", &[model]),
                x.number(known.variant),
                ties,
            );
        }
        for (index, value) in known.fields.iter_mut().enumerate() {
            let field = self.field_type(&ty, known.variant, count(index));
            let decoded = self.decode(&field, field_model(x, model, count(index)));
            value.path = x.on(tie(x, self.value_type(&field), decoded, value.term, ties));
        }
    }

    /// Declares a cut, the steps after it and their lemma. The state has been restated, and goes on there.
    pub(crate) fn begin_lemma(&mut self, label: Label, cut: Expr<'a>) -> AfterCut<'a> {
        let (x, number, rest, needs) = (
            self.exprs,
            label.number,
            Holes::new(self.exprs),
            self.exprs.common("needs"),
        );
        self.state.rest = rest;
        self.walk.is_reachable = true;

        let cut = self.declare_for_cuts(&format!("cut-{number}"), x.library("Cut"), cut);
        x.fill(label.cut, cut);
        let steps = self.declare(
            &format!("steps-{number}"),
            Role::Abbreviation,
            x.library("Steps"),
            x.at(rest.steps),
        );

        let ty = x.call(
            "Answered",
            &[
                self.cite_inner("claims"),
                self.cite_inner("cuts"),
                x.number(number),
                steps,
            ],
        );
        let proof = x.function(
            &["sizes", "ends", "models", "known"],
            x.add(Node::LemmaProof(self.asked.parts.entry_count(), x.at(rest.proof))),
        );
        let lemma = self.declare_unread(
            &format!("from-{number}"),
            Role::Lemma,
            x.pi(needs, self.needs_type(), ty),
            x.lambda(needs, x.pair(proof, x.at(rest.lemmas))),
        );
        AfterCut {
            steps,
            lemma: x.apply(lemma, &[x.bound(needs)]),
        }
    }

    /// The four functions of an `async fn` share these.
    pub(crate) fn declare_for_cuts(
        &mut self,
        suffix: &str,
        ty: Expr<'a>,
        body: Expr<'a>,
    ) -> Expr<'a> {
        let (x, Some(future)) = (self.exprs, self.future) else {
            return self.declare_unread(suffix, Role::Abbreviation, ty, body);
        };
        let ty = x.arrow(x.library("Model"), ty);
        let body = x.function(&["arguments"], body);
        x.apply(
            self.declare_carried(future.items, suffix, ty, body),
            &[x.the("arguments")],
        )
    }

    /// The proof of the `Known` that `target` was restated to. `record` is a value of its record.
    pub(crate) fn arrival(&mut self, target: &State<'a>, record: Expr<'a>) -> Expr<'a> {
        let (x, mut ties) = (self.exprs, Vec::new());
        self.arrive_with_variables(target, &mut ties);
        self.arrive_passed(target, &mut ties);
        if let Some(machine) = self.state.machine {
            ties.push(x.along(machine.path));
        }
        for measure in &self.state.measures {
            if let Some(it) = measure {
                ties.push(it.is_size);
            }
        }
        ties.push(x.along(self.state.this_call.typed.path));
        for it in &self.state.parameters {
            ties.push(x.along(it.original.typed.path));
        }
        self.arrive_matched(target, &mut ties);
        for wanted in &target.variants {
            let Some(found) = self.state.variant_at(wanted.place) else {
                return self
                    .lost("a variant that one of the paths to here doesn't know")
                    .term;
            };
            if self.variant_count(wanted.place) > 1 {
                ties.push(found.proof);
            }
            for field in &found.fields {
                ties.push(x.along(field.path));
            }
        }
        for (flag, _) in &target.flags {
            ties.push(x.along(self.flag_on(&self.state, flag.place).path));
        }
        self.arrive_with_tags(target, &mut ties);
        self.arrive_with_leftovers(target, &mut ties);
        self.arrive_retested(target, &mut ties);
        if let Some(io) = self.state.io {
            ties.extend_from_slice(&[x.along(io.old.path), x.along(io.now.path), io.is_allowed]);
        }
        self.arrive_with_debts(&mut ties);
        if target.rest_model.is_some()
            && let Some(rest) = self.state.rest_model
        {
            ties.push(x.along(rest.path));
        }
        if self.ties.keeps_all {
            return x.pair(record, ties_record(x, Braces::Value, &ties));
        }
        let known = match &target.since_cut.record {
            Some(it) => self.ties.add_record(x, it.number, record, x.unit()),
            None => record,
        };
        x.pair(known, self.ties.add_arrival(x, target.since_cut.ties, ties))
    }

    /// This path is the only way to the label.
    pub(crate) fn pass_label(&mut self, label: Label) -> AfterCut<'a> {
        let (record, old) = (self.record_now(), self.state.copy());
        let known = self.restate(&record);
        let after_cut = self.begin_lemma(label, self.exprs.call("a_cut", &[known]));

        let new = self.resume(old);
        let known = self.witness(&record);
        let arrived = self.arrival(&new, known);
        self.conclude(arrived);
        self.resume(new);
        after_cut
    }

    /// The same, but no lemma starts there. Gives what is known.
    pub(crate) fn stop_at(&mut self, label: Label) -> Arc<Record<'a>> {
        let (x, record, old) = (self.exprs, self.record_now(), self.state.copy());
        let cut = x.call("a_cut", &[self.restate(&record)]);
        x.fill(
            label.cut,
            self.declare_inner(
                &format!("cut-{}", label.number),
                Role::Abbreviation,
                x.library("Cut"),
                cut,
            ),
        );

        let new = self.resume(old);
        let known = self.witness(&record);
        let arrival = self.arrival(&new, known);
        self.conclude(arrival);
        self.resume(new);
        record
    }

    pub(crate) fn count_drop(&mut self) {
        let since_cut = &mut self.state.since_cut;
        since_cut.step_count = since_cut.step_count.saturating_add(EXTRA_STEPS_PER_DROP);
    }

    pub(crate) fn cut_if_long(&mut self) {
        let since = &self.state.since_cut;
        if since.step_count >= STEPS_PER_LEMMA || since.change_count >= CHANGES_PER_LEMMA {
            let (x, rest, label) = (self.exprs, self.state.rest, self.new_label());
            let after_cut = self.pass_label(label);
            x.fill(
                rest.steps,
                x.call("cut", &[x.number(label.number), after_cut.steps]),
            );
            x.fill(rest.lemmas, after_cut.lemma);
        }
    }
}
