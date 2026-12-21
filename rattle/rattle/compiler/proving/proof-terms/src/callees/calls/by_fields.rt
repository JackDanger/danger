// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Proves what a derived drop says of its fields, from each field's own drop.

use crate::builder::Builder;
use crate::callees::bounds::Called;
use crate::callees::bounds::defaults::as_any;
use crate::handles::{Place, Step};
use crate::ownership::values::Typed;
use crate::terms::expr::{Expr, count};
use crate::terms::instances::Type;
use statements::{ByFields, FieldAt};
use types::{HeadRef, ImplRef, OwnerRef};

/// The variant that is being dropped.
#[derive(Drop)]
struct Dropped<'a> {
    /// The fields that a claim lists, as a goal names their places.
    places: Vec<String>,
    /// That the receiver is this variant. A struct needs none.
    is: Option<Expr<'a>>,
}

impl<'a> Builder<'a> {
    /// A field's `total_if`, from its owner's. `name` is the call's.
    pub(super) fn field_ends(
        &mut self,
        called: &Called<'a>,
        name: &str,
        values: &[Typed<'a>],
        decoded: &[Expr<'a>],
    ) -> Option<Expr<'a>> {
        let (x, variant) = (self.exprs, self.dropped(&self.by_fields()?.counted)?);
        let by_fields = match variant.position_of(name) {
            Some(position) => {
                let (claim, whole) = self.of_receiver("fields_end")?;
                let total = whole.forward(x, x.the("total"));
                let all = self.moved("of_its_variant", claim, &variant, total);
                self.clause(called.function, "total_if", &called.arguments, values)
                    .backward(x, self.nth_part(all, position))
            }
            None => self.always_ends(called, decoded)?,
        };
        if !self.keeps_marks_too() {
            return Some(by_fields);
        }

        let by_marks = self.always_ends(called, decoded)?;
        let cases = [
            x.the("total"),
            x.function(&["total"], by_marks),
            x.function(&["total"], by_fields),
        ];
        Some(x.call("either_way", &cases))
    }

    /// The owner's `panics_only_if`, from a field's `cause`.
    pub(super) fn field_panics(
        &mut self,
        called: &Called<'a>,
        name: &str,
        values: &[Typed<'a>],
        by_marks: Option<Expr<'a>>,
    ) -> Option<Expr<'a>> {
        let (x, variant) = (self.exprs, self.dropped(&self.by_fields()?.counted)?);
        let Some(position) = variant.position_of(name) else {
            // It never panics, so this proves anything.
            return by_marks;
        };

        let effects = self.clause(called.function, "allows", &called.arguments, values);
        let cause = self.panics(effects).forward(x, x.the("cause"));
        let any = as_any(x, cause, position);

        let (claim, whole) = self.of_receiver("fields_panic")?;
        let by_fields = whole.backward(x, self.moved("of_the_whole", claim, &variant, any));
        if self.keeps_marks_too() {
            return Some(x.pair(by_marks?, by_fields));
        }
        Some(by_fields)
    }

    /// Its `dropped`, at a return.
    pub(super) fn fields_are_dropped(&self) -> Option<Expr<'a>> {
        let (variant, mut facts) = (self.dropped(&self.by_fields()?.shown)?, Vec::new());
        for place in &variant.places {
            facts.push(match self.fact_named(&format!("drop-{place}")) {
                Some(fact) => fact,
                None => self.exprs.lifted(self.fact_named(&format!("end-{place}"))?),
            });
        }

        let last = facts.pop().unwrap_or(self.exprs.unit());
        let claim = self.cite_at(self.own, "shows", &self.itself().arguments);
        Some(self.moved(
            "of_the_whole",
            claim,
            &variant,
            self.exprs.nested(&facts, last),
        ))
    }

    pub(super) fn note_asked(&mut self, called: &Called<'a>) {
        if self.is_derived("drops_nothing") {
            let asked = match called.function.declared.owner() {
                OwnerRef::Impl(it) => Some(self.type_of_callee(it.self_ty(), called)),
                _ => called.arguments.first().cloned(),
            };
            self.calling.asked_types.extend(asked);
        }
    }

    /// The clause of a derived `drops_nothing`, whose result is the `&` of its calls'.
    pub(super) fn fields_drop_nothing(&mut self) -> Option<Expr<'a>> {
        let (x, OwnerRef::Impl(owner)) = (self.exprs, self.own.declared.owner()) else {
            return None;
        };
        if !self.is_derived("drops_nothing") {
            return None;
        }
        let shown = self.plan.summaries().by_fields(owner.id()).shown;
        if shown.is_empty() {
            return Some(x.constantly(x.constantly(x.unit())));
        }

        if self.calling.asked_types.is_empty() {
            let lemmas = statements::deriving_module(owner.trait_of()?).child("Drops");
            return Some(x.global(&lemmas, "said_no"));
        }

        let (itself, answers) = (self.itself(), self.answers(owner)?);
        let whole = self.type_of_callee(owner.self_ty(), &itself);
        let mut premises = Vec::new();
        for &(variant, index) in &shown {
            let field = self.field_type(&whole, count(variant), count(index));
            premises.push(self.answer_for(&field, &answers)?);
        }
        let of_all = self.cite_at(self.own, "shows", &itself.arguments);
        Some(x.function(&["is-yes"], x.apply(of_all, &premises)))
    }

    fn answer_for(&self, field: &Type<'a>, answers: &[Expr<'a>]) -> Option<Expr<'a>> {
        for (asked, answer) in self.calling.asked_types.iter().zip(answers) {
            if self.is_same_type(asked, field) {
                return Some(*answer);
            }
        }
        None
    }

    /// What each call shows of any value, given that the result `is-yes`.
    fn answers(&self, owner: ImplRef<'a>) -> Option<Vec<Expr<'a>>> {
        let x = self.exprs;
        let lemmas = statements::deriving_module(owner.trait_of()?).child("Drops");
        let (mut calls, mut so_far) = (Vec::new(), Vec::new());
        for entry in &self.state.entries() {
            if let [result, ensured, ..] = self.asked.parts.of(*entry) {
                so_far.push(match so_far.last() {
                    Some(&earlier) => x.call("boolean_and", &[earlier, result.term]),
                    None => result.term,
                });
                calls.push((result.term, ensured.term));
            }
        }

        let (mut answers, mut is_yes) = (Vec::new(), x.the("is-yes"));
        so_far.pop();
        while let Some((result, ensured)) = calls.pop() {
            let mut its = is_yes;
            if let Some(earlier) = so_far.pop() {
                let both = [earlier, result, is_yes];
                its = x.apply(x.global(&lemmas, "latest"), &both);
                is_yes = x.apply(x.global(&lemmas, "earlier"), &both);
            }
            answers.push(x.apply(ensured, &[its]));
        }
        answers.reverse();
        Some(answers)
    }

    pub(crate) fn shows_its_fields(&self) -> bool {
        matches!(&self.by_fields(), Some(it) if !it.shown.is_empty())
    }

    /// Then each field is given up by itself, so that it has a fact of its own.
    pub(crate) fn shows_fields_of(&self, place: Place<'a>) -> bool {
        let places = self.function.places();
        let receiver = places.of(places.root(place));
        self.is_receiver(receiver)
            && places.find(receiver, Step::Deref) == Some(place)
            && self.shows_its_fields()
    }

    /// Whether it ends if either its marks or its fields say so.
    pub(crate) fn keeps_marks_too(&self) -> bool {
        self.own.summary().keeps_defaults
            && matches!(&self.by_fields(), Some(it) if !it.counted.is_empty())
    }

    fn by_fields(&self) -> Option<ByFields> {
        match &self.own.declared.owner() {
            OwnerRef::Impl(it) if self.is_derived("drop") => Some(
                self.plan.summaries().by_fields(it.id()),
            ),
            _ => None,
        }
    }

    fn dropped(&self, listed: &[FieldAt]) -> Option<Dropped<'a>> {
        let (OwnerRef::Impl(owner), false) = (self.own.declared.owner(), listed.is_empty()) else {
            return None;
        };
        let HeadRef::Named(ty) = owner.self_ty().head_ref() else {
            return None;
        };

        let (mut name, mut is) = (ty.get().variants().first()?.name(), None);
        if let Some((variant, proof)) = self.matched_variant(ty) {
            name = variant.name();
            is = Some(proof);
        }

        let mut places = Vec::new();
        for &(position, index) in listed {
            let variant = ty.get().variants().get(position)?;
            if variant.name() == name {
                let field = statements::field_name(variant.fields().get(index)?);
                places.push(format!("value-{field}"));
            }
        }
        Some(Dropped { places, is })
    }

    /// One of its claims at this call, and the same at the receiver.
    fn of_receiver(&self, part: &str) -> Option<(Expr<'a>, Typed<'a>)> {
        let (x, call) = (self.exprs, self.guaranteed_call());
        let claim = self.cite_at(self.own, part, &self.itself().arguments);
        let receiver = self.state.parameters.first()?.original.typed;
        Some((
            x.apply(claim, &[call.term]),
            Typed::apply(x, claim, &[call, receiver]),
        ))
    }

    fn moved(
        &self,
        lemma: &str,
        claim: Expr<'a>,
        variant: &Dropped<'a>,
        proof: Expr<'a>,
    ) -> Expr<'a> {
        match variant.is {
            Some(is) => self.exprs.apply(
                self.import(&statements::logic(lemma), &[]),
                &[claim, is, proof],
            ),
            None => proof,
        }
    }

    fn fact_named(&self, name: &str) -> Option<Expr<'a>> {
        let word = self.exprs.word(name);
        for entry in &self.state.entries() {
            if entry.binder.name == word {
                return Some(self.asked.parts.of(*entry).first()?.term);
            }
        }
        None
    }
}

impl Dropped<'_> {
    fn position_of(&self, call: &str) -> Option<usize> {
        let place = call.strip_prefix("drop-")?;
        for (position, other) in self.places.iter().enumerate() {
            if other.as_str() == place {
                return Some(position);
            }
        }
        None
    }
}
