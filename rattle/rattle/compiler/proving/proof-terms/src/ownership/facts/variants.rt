// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An enum has a fact for each variant: if it is that one, its fields have theirs.

use super::stated::{conjoined, conjoining};
use super::{Fact, Part, half};
use crate::builder::Builder;
use crate::ownership::values::Typed;
use crate::terms::expr::{Binder, Braces, Expr, Exprs, Node, count};
use crate::terms::instances::Type;
use types::HeadRef;

/// How those follow from the checker's fact, which is about the model's variant.
#[derive(Clone, Copy)]
pub(super) struct ByVariant<'a> {
    lemma: Expr<'a>,
    /// For each variant, the proof of its fields' facts from the checker's.
    of_each: Expr<'a>,
    /// The record, from `by_cases`.
    record: Expr<'a>,
}

impl<'a> ByVariant<'a> {
    pub(super) fn proof(self, x: &'a Exprs, checked: Expr<'a>) -> Expr<'a> {
        let by_cases = x.apply(self.lemma, &[checked, self.of_each]);
        x.add(Node::Let(x.common("by_cases"), by_cases, self.record))
    }
}

/// What the variants so far give, under their names.
#[derive(Drop)]
struct Gathered<'a> {
    /// Their facts, as functions of their fields.
    cases: Vec<(Binder<'a>, Expr<'a>)>,
    of_each: Vec<Expr<'a>>,
    // These leave out a variant that has no fact.
    terms: Vec<(Binder<'a>, Expr<'a>)>,
    paths: Vec<(Binder<'a>, Expr<'a>)>,
    proofs: Vec<(Binder<'a>, Expr<'a>)>,
}

fn field_binder<'a>(x: &'a Exprs, index: usize) -> Binder<'a> {
    x.common(&format!("this-field-{index}"))
}

fn of_fields<'a>(x: &'a Exprs, field_count: usize, mut body: Expr<'a>) -> Expr<'a> {
    for index in (0..field_count).rev() {
        body = x.lambda(field_binder(x, index), body);
    }
    body
}

pub(super) fn all_fields<'a>(variants: &[Vec<Type<'a>>]) -> Vec<Type<'a>> {
    let mut all = Vec::new();
    for fields in variants {
        all.append(&mut fields.clone());
    }
    all
}

impl<'a> Builder<'a> {
    /// Each variant's fields, unless its reader doesn't compute or `empty.rt` describes it. One with a
    /// single variant may be opened, as a struct is.
    pub(super) fn variants_shown(&mut self, ty: &Type<'a>) -> Option<Vec<Vec<Type<'a>>>> {
        if self.is_recursive(ty.named)
            || self.has_recursive_reader(ty.named)
            || self.has_empty_variant(ty)
        {
            return None;
        }
        let variants = self.field_types(ty);
        (variants.len() > 1).then_some(variants)
    }

    /// One part for each field of each variant, unless the enum was computed.
    pub(super) fn any_fields(&self, whole: &Part<'a>, variants: &[Vec<Type<'a>>]) -> Vec<Part<'a>> {
        let (x, mut parts) = (self.exprs, Vec::new());
        if !self.is_named(whole.value.term) {
            return parts;
        }

        for fields in variants {
            let mut position = Vec::new();
            for (index, ty) in fields.iter().enumerate() {
                let field = Typed::fixed(x.bound(field_binder(x, index)));
                parts.push(Part::new(ty, field, String::new(), half(&position, false)));
                position.push(true);
            }
        }
        parts
    }

    /// From those of each such part.
    pub(super) fn variant_facts(
        &self,
        whole: &Part<'a>,
        variants: &[Vec<Type<'a>>],
        mut inner: Vec<Vec<Fact<'a>>>,
    ) -> Vec<Fact<'a>> {
        let (x, HeadRef::Named(data)) = (self.exprs, whole.ty.named) else {
            return Vec::new();
        };

        let mut all = Gathered {
            cases: Vec::new(),
            of_each: Vec::new(),
            terms: Vec::new(),
            paths: Vec::new(),
            proofs: Vec::new(),
        };
        inner.reverse();
        for (variant, fields) in data.get().variants().iter().zip(variants.iter()) {
            let mut facts = Vec::new();
            for _ in 0..fields.len() {
                facts.append(&mut inner.pop().unwrap_or_default());
            }
            self.gather_variant(whole, x.common(variant.name()), fields, &facts, &mut all);
        }
        if all.terms.is_empty() {
            return Vec::new();
        }

        let holds = x.cases(&statements::constructors(data), &all.cases);
        vec![self.fact_of_variants(whole, holds, &all)]
    }

    fn gather_variant(
        &self,
        whole: &Part<'a>,
        name: Binder<'a>,
        fields: &[Type<'a>],
        facts: &[Fact<'a>],
        all: &mut Gathered<'a>,
    ) {
        let (x, variant) = (self.exprs, count(all.cases.len()));
        let holds = conjoined(x, facts);
        all.cases
            .push((name, of_fields(x, fields.len(), holds.of_models(x))));
        all.of_each
            .push(x.function(&["holds"], conjoining(x, facts)));
        if holds.term == x.library("NoFact") {
            return;
        }

        let mut built = self.constructor(&whole.ty, variant);
        for index in 0..fields.len() {
            built = x.apply(built, &[x.bound(field_binder(x, index))]);
        }
        let is = self.equation(self.value_type(&whole.ty), whole.value, Typed::fixed(built));
        all.terms.push((
            name,
            self.for_all_fields(fields, x.arrow(is.term, holds.term)),
        ));
        all.paths.push((
            name,
            self.for_all_fields(fields, x.arrow(is.path, holds.path)),
        ));
        all.proofs.push((
            name,
            of_fields(x, fields.len(), x.apply(x.the("by_cases"), &[built])),
        ));
    }

    fn for_all_fields(&self, fields: &[Type<'a>], mut claim: Expr<'a>) -> Expr<'a> {
        let x = self.exprs;
        for index in (0..fields.len()).rev() {
            if let Some(ty) = fields.get(index) {
                claim = x.pi(field_binder(x, index), self.value_type(ty), claim);
            }
        }
        claim
    }

    /// `holds` gives a value's facts by cases.
    fn fact_of_variants(&self, whole: &Part<'a>, holds: Expr<'a>, all: &Gathered<'a>) -> Fact<'a> {
        let (x, ty) = (self.exprs, &whole.ty);
        let claim = Typed {
            term: x.record(Braces::Product, &all.terms),
            path: x.record(Braces::Product, &all.paths),
        };
        let mut fact = Fact::new(
            format!("{}-variants", whole.name),
            claim,
            half(&whole.position, true),
        );
        fact.by_variant = Some(ByVariant {
            lemma: x.call(
                "by_its_variant",
                &[self.value_type(ty), self.reader(ty), holds],
            ),
            of_each: x.nested(&all.of_each, x.unit()),
            record: x.record(Braces::Value, &all.proofs),
        });
        fact.not_plain()
    }
}
