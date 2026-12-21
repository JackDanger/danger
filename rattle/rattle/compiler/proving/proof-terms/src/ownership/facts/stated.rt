// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A value has the `facts` that its type states, by the law that the type's crate proves.

use super::repeated::About;
use super::{Fact, Part, half};
use crate::builder::Builder;
use crate::ownership::values::Typed;
use crate::terms::expr::{Expr, Exprs, Node};
use crate::terms::instances::Type;
use statements::Library;
use types::{Head, HeadRef, Parameter};

/// The checker's facts of a type argument, with its laws for an owner and for a `&`.
#[derive(Drop)]
pub(super) struct Argument<'a> {
    pub(super) about: About<'a>,
    pub(super) facts: Expr<'a>,
    pub(super) owned: Expr<'a>,
    pub(super) shared: Expr<'a>,
}

/// An argument's `T-facts` and its `HasFacts`.
pub(super) type Shown<'a> = (Expr<'a>, Expr<'a>);

/// The law takes two for each argument, so that is how a size counts them.
pub(super) fn each_twice<'a>(arguments: &[Type<'a>]) -> Vec<Type<'a>> {
    let mut all = arguments.to_vec();
    all.append(&mut arguments.to_vec());
    all
}

/// The plain ones, as one claim.
pub(super) fn conjoined<'a>(x: &'a Exprs, facts: &[Fact<'a>]) -> Typed<'a> {
    let mut all = None;
    for fact in facts.iter().rev() {
        if fact.is_plain {
            let claim = fact.claim.as_written(x);
            all = Some(match all {
                Some(later) => Typed::apply(x, x.library("BothFacts"), &[claim, later]),
                None => claim,
            });
        }
    }
    all.unwrap_or(Typed::fixed(x.library("NoFact")))
}

/// Proves that from the checker's facts, which are `holds`.
pub(super) fn conjoining<'a>(x: &'a Exprs, facts: &[Fact<'a>]) -> Expr<'a> {
    let mut all = None;
    for fact in facts.iter().rev() {
        if fact.is_plain {
            let proof = x.convert(fact.claim.term, fact.proof(x, x.the("holds")), false);
            all = Some(match all {
                Some(later) => x.pair(proof, later),
                None => proof,
            });
        }
    }
    all.unwrap_or(x.unit())
}

/// All but the first, which is the declarations.
fn source_arguments<'a>(x: &'a Exprs, mut source: Expr<'a>) -> Vec<Expr<'a>> {
    let mut all = Vec::new();
    while let Node::Apply(function, argument) = x.node(source) {
        all.push(argument);
        source = function;
    }
    all.pop();
    all.reverse();
    all
}

impl<'a> Builder<'a> {
    /// Its type arguments, if the function can use its law.
    pub(super) fn stated_arguments(&self, ty: &Type<'a>) -> Option<Vec<Type<'a>>> {
        let HeadRef::Named(data) = ty.named else {
            return None;
        };
        if !self.planned.uses().contains(&goals::Use::Facts(data.id()))
            || self.state.machine.is_none()
            || !self.has_lasting_bounds(ty)
        {
            return None;
        }

        let (parameters, mut arguments) = (data.item().generics().parameters(), Vec::new());
        for (parameter, part) in parameters.iter().zip(ty.parts.iter()) {
            if matches!(parameter, Parameter::Type(_)) {
                arguments.push(part.clone());
            }
        }
        Some(arguments)
    }

    /// The law needs each type that an `unsafe trait` bounds to last. One does if its impl takes nothing.
    fn has_lasting_bounds(&self, ty: &Type<'a>) -> bool {
        for (index, witness) in ty.parts.iter().enumerate() {
            if let Some(of) = self.bound_at(ty.named, index)
                && statements::is_relied_on(of)
                && !(matches!(witness.head, Head::Impl(_))
                    && witness.parts.is_empty()
                    && witness.lifetimes.is_empty())
            {
                return false;
            }
        }
        true
    }

    pub(super) fn any_arguments(&self, whole: &Part<'a>, arguments: &[Type<'a>]) -> Vec<Part<'a>> {
        let mut parts = Vec::new();
        for ty in arguments {
            parts.push(Part::item(self.exprs, ty, whole.name.clone()));
        }
        parts
    }

    /// Given each argument's.
    pub(super) fn stated_facts(
        &self,
        part: &Part<'a>,
        types: &[Type<'a>],
        inner: &[Vec<Fact<'a>>],
    ) -> Vec<Fact<'a>> {
        let (x, Some(target)) = (self.exprs, self.state.machine) else {
            return Vec::new();
        };
        if !self.is_named(part.value.term) {
            return Vec::new();
        }

        let mut arguments = vec![target];
        for (ty, facts) in types.iter().zip(inner.iter()) {
            let holds = conjoined(x, facts).of_item(x);
            arguments.push(match self.name_of_holds(ty, holds.term) {
                Some(name) => Typed::fixed(name),
                None => holds,
            });
        }
        arguments.push(part.value);
        let claim = Typed::apply(x, self.stated_predicate(&part.ty), &arguments);
        vec![Fact::new(
            format!("{}-facts", part.name),
            claim.raised(x),
            half(&part.position, false)
        )]
    }

    fn stated_predicate(&self, ty: &Type<'a>) -> Expr<'a> {
        match self.cite_part_of_type(ty, "facts") {
            Some(it) => it,
            None => self.unstated(),
        }
    }

    /// The type's `Facts` in the table, and the law's `HasFacts`. `lasts` shows that its lifetimes do.
    pub(super) fn describe_stated(
        &mut self,
        ty: &Type<'a>,
        arguments: &[Shown<'a>],
        lasts: Expr<'a>,
    ) -> (Expr<'a>, Expr<'a>) {
        let (x, mut each, mut shown) = (self.exprs, Vec::new(), Vec::new());
        for (holds, proof) in arguments {
            each.push(*holds);
            shown.push(*proof);
        }

        let (target, during) = (x.field(x.the("declarations"), "target"), x.the("during"));
        let holds = x.apply(x.apply(self.stated_predicate(ty), &[target]), &each);
        let premises = [
            during,
            lasts,
            x.call("static_lasts", &[during]),
            x.refl(),
            x.nested(&shown, x.unit()),
        ];
        (
            x.call(
                "of_decoded",
                &[self.value_type(ty), self.decoder(ty), holds],
            ),
            x.apply(x.apply(self.stated_law(ty), &each), &premises),
        )
    }

    pub(super) fn show_argument(&mut self, it: Argument<'a>) -> Shown<'a> {
        let (holds, proof) = self.describe_argument(&it);
        let x = self.exprs;
        let source = self.source_type(it.about.described());
        let sides = [
            x.the("during"),
            x.value(&[("source", source), ("Holds", holds)]),
        ];
        let claim = self.logic("RattleGenerated.StatedFacts", "HasFacts", &sides);
        (holds, self.keep_law(it.about, holds, claim, proof))
    }

    /// The table has no goal's name for the target.
    fn describe_argument(&mut self, it: &Argument<'a>) -> Shown<'a> {
        let (x, named, ty) = (self.exprs, self.state.machine, it.about.described());
        self.state.machine = Some(Typed::fixed(x.field(x.the("declarations"), "target")));
        self.tables.repeated.are_cited = true;
        let facts = self.facts_in(Part::item(x, ty, String::new()));
        let holds = self.name_holds(ty, conjoined(x, &facts).of_item(x).term, facts.len());
        self.tables.repeated.are_cited = false;
        self.state.machine = named;

        let proof = x.function(&["ends", "model", "holds"], conjoining(x, &facts));
        let about = x.call(
            "from_facts",
            &[x.the("during"), self.source_type(ty), holds],
        );
        (
            holds,
            x.apply(about, &[it.facts, it.owned, it.shared, proof]),
        )
    }

    /// At the type's arguments.
    fn stated_law(&self, ty: &Type<'a>) -> Expr<'a> {
        let (x, HeadRef::Named(data)) = (self.exprs, ty.named) else {
            return self.unstated();
        };
        let path = data.item().path();
        let head = self.import(&Library::Contracts.cite(path, "head"), &[]);
        let law = self.import(&Library::Contracts.cite(path, "facts-law"), &[]);
        let (givens, id) = (self.own_givens(), x.field(head, "id"));
        let is_shown = self.logic("RattleGenerated.StatedFacts", "IsShown", &[]);
        let holds = self.found_as(
            x.apply(law, &[x.the("declarations"), is_shown]),
            x.call("by_its_law", &[givens, id, law, x.refl()]),
        );
        x.apply(holds, &source_arguments(x, self.source_type(ty)))
    }
}
