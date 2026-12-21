// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A large value's facts come from the checker's by one lemma for its type, which the crate's functions
//! share. Otherwise antt would unfold the type's reader again for each fact.

use super::{Fact, Part};
use crate::Role;
use crate::builder::Builder;
use crate::ownership::values::{Typed, Value};
use crate::terms::digests::has_parameters;
use crate::terms::expr::{Binder, Braces, Expr, Hole, Node};
use crate::terms::instances::Type;

/// If the ways to them are shorter in all, each is proved by itself.
const FEWEST_STEPS: usize = 12;

/// A fact whose proof waits for the tables.
#[derive(Drop)]
struct Waiting<'a> {
    proof: Hole,
    /// After the value's name.
    name: String,
    position: Vec<bool>,
    by_itself: Expr<'a>,
}

/// A step that recalls a value's facts.
#[derive(Drop)]
pub(crate) struct FactsRecalled<'a> {
    row: u32,
    /// The proof from that step on, and the same once the lemma is applied.
    from: Hole,
    rest: Hole,
    read: Binder<'a>,
    value: Value<'a>,
    target: Typed<'a>,
    all: Expr<'a>,
    facts: Vec<Waiting<'a>>,
}

fn field_name(position: usize) -> String {
    format!("fact-{position}")
}

impl<'a> Fact<'a> {
    /// Whether it says the same of any value of the type, wherever that is.
    fn is_of_the_value(&self) -> bool {
        self.is_plain || self.by_variant.is_some()
    }
}

impl<'a> Builder<'a> {
    /// The fact as a goal's record has it, from the checker's `all`.
    pub(super) fn witness_of_fact(&self, fact: &Fact<'a>, all: Expr<'a>) -> Expr<'a> {
        let x = self.exprs;
        let proof = fact.claim.forward(x, fact.proof(x, all));
        x.convert(fact.claim.term, proof, false)
    }

    /// The same for each of the facts of the value `name`.
    pub(super) fn witnesses_of_facts(
        &mut self,
        (ty, name, value): (&Type<'a>, &str, Value<'a>),
        facts: &[Fact<'a>],
        all: Expr<'a>,
    ) -> Vec<Expr<'a>> {
        let (x, mut proofs, mut waiting) = (self.exprs, Vec::new(), Vec::new());
        let mut steps = 0usize;
        for fact in facts {
            steps = steps.saturating_add(fact.position.len());
        }
        let waits = steps >= FEWEST_STEPS
            && !self.keeps_numbers
            && !has_parameters(ty)
            && !self.has_openings();
        for fact in facts {
            let by_itself = self.witness_of_fact(fact, all);
            match fact.name.strip_prefix(name) {
                Some(own) if waits && fact.is_of_the_value() => {
                    let proof = x.hole();
                    proofs.push(x.at(proof));
                    waiting.push(Waiting {
                        proof,
                        name: String::from(own),
                        position: fact.position.clone(),
                        by_itself,
                    });
                }
                _ => proofs.push(by_itself),
            }
        }

        if !waiting.is_empty() {
            let (from, rest) = (self.state.rest.proof, x.hole());
            self.state.rest.proof = rest;
            let (row, usual) = (
                self.type_number(ty),
                x.field(x.the("declarations"), "target"),
            );
            self.tables.facts_recalled.push(FactsRecalled {
                row,
                from,
                rest,
                read: x.fresh("read"),
                value,
                target: self.state.machine.unwrap_or(Typed::fixed(usual)),
                all,
                facts: waiting,
            });
        }
        proofs
    }

    /// `shown` is the row's `Facts`, unless those go into opened structs.
    pub(crate) fn prove_recalled(&mut self, row: u32, ty: &Type<'a>, shown: Option<Expr<'a>>) {
        let (mut own, mut others) = (Vec::new(), Vec::new());
        for it in std::mem::take(&mut self.tables.facts_recalled) {
            if it.row == row {
                own.push(it);
            } else {
                others.push(it);
            }
        }
        self.tables.facts_recalled = others;
        if own.is_empty() {
            return;
        }

        let x = self.exprs;
        let (facts, lemma) = match shown {
            Some(shown) if self.tables.repeated.may_share => self.reading(ty, shown),
            _ => (Vec::new(), None),
        };
        for it in &own {
            let mut whole = x.at(it.rest);
            if let Some((claims, lemma)) = lemma {
                let read = x.apply(lemma, &[x.ends(), it.value.model, it.all]);
                let claims = Typed::apply(x, claims, &[it.target, it.value.typed]);
                whole = x.add(Node::Let(it.read, claims.forward(x, read), whole));
            }
            x.fill(it.from, whole);

            for fact in &it.facts {
                let is_same = |it: &Fact<'a>| it.name == fact.name && it.position == fact.position;
                let proof = match (lemma, facts.iter().position(is_same)) {
                    (Some(_), Some(position)) => x.field(x.bound(it.read), &field_name(position)),
                    _ => fact.by_itself,
                };
                x.fill(fact.proof, proof);
            }
        }
    }

    /// Those facts of any value of the type, their record at a target and a value, and the lemma that gives it.
    fn reading(
        &mut self,
        ty: &Type<'a>,
        shown: Expr<'a>,
    ) -> (Vec<Fact<'a>>, Option<(Expr<'a>, Expr<'a>)>) {
        let (x, named) = (self.exprs, self.state.machine);
        if named.is_some() {
            self.state.machine = Some(Typed::fixed(x.the("any-target")));
        }
        let item = Typed::fixed(x.the("item"));
        let mut facts = self.facts_in(Part::new(ty, item, String::new(), Vec::new()));
        self.state.machine = named;
        facts.retain(|it| it.is_of_the_value());
        let shared = self.share_reading(ty, shown, &facts);
        (facts, shared)
    }

    fn share_reading(
        &mut self,
        ty: &Type<'a>,
        shown: Expr<'a>,
        facts: &[Fact<'a>],
    ) -> Option<(Expr<'a>, Expr<'a>)> {
        let (x, mut claims, mut proofs) = (self.exprs, Vec::new(), Vec::new());
        for (position, fact) in facts.iter().enumerate() {
            let field = x.common(&field_name(position));
            claims.push((field, x.as_written(fact.claim.term)));
            proofs.push((field, self.witness_of_fact(fact, x.the("holds"))));
        }
        let sort = x.arrow(self.value_type(ty), x.add(Node::Universe(0)));
        let claims = self.share_by_hash(
            "read",
            Role::Abbreviation,
            x.arrow(x.library("Target"), sort),
            x.function(&["any-target", "item"], x.record(Braces::Product, &claims)),
        )?;

        let (ends, model) = (x.common("ends"), x.common("model"));
        let decoded = self.decode(&self.at_static(ty), x.bound(model));
        let target = x.field(x.the("declarations"), "target");
        let holds = x.apply(shown, &[x.bound(model), x.bound(ends)]);
        let claim = x.arrow(holds, x.apply(claims, &[target, decoded]));
        let claim = x.pi(model, x.library("Model"), claim);
        let proof = x.add(Node::Let(x.common("item"), decoded, x.record(Braces::Value, &proofs)));
        let proof = x.add(Node::Let(x.common("any-target"), target, proof));
        let lemma = self.share_by_hash(
            "reading",
            Role::Lemma,
            x.pi(ends, x.library("Ends"), claim),
            x.function(&["ends", "model", "holds"], proof),
        )?;
        Some((claims, lemma))
    }
}
