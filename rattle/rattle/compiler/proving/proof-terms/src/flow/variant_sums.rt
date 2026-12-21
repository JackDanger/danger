// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Sums over an enum's variants. A long one gets a definition and a lemma, which each arm and join cites.

use crate::Role;
use crate::builder::Builder;
use crate::flow::branches::{any_of, by_variant};
use crate::flow::tags::every_tag;
use crate::handles::{Arms, Callee, Place, Rvalue, Statement};
use crate::ownership::values::{Typed, Value};
use crate::terms::expr::{Braces, Expr, Node, count};
use types::LangItem;

/// A sum over more variants than this has a definition.
const MOST_UNNAMED: usize = 16;

/// A number that was read from an enum, and what it is for each variant.
#[derive(Clone, Copy)]
pub(crate) struct Numbered<'s, 'a> {
    pub(crate) number: Expr<'a>,
    pub(crate) ty: Expr<'a>,
    pub(crate) each: &'s [Expr<'a>],
    /// Otherwise it is the variant's position.
    pub(crate) tag: Option<TagRead<'a>>,
}

/// What the rule for reading a tag's bytes gave.
#[derive(Clone, Copy)]
pub(crate) struct TagRead<'a> {
    /// The integer's type, the counts of fields and the tags.
    pub(crate) about: [Expr<'a>; 3],
    pub(crate) reader: Expr<'a>,
    pub(crate) made: Expr<'a>,
    pub(crate) fact: Expr<'a>,
}

impl<'a> Builder<'a> {
    /// It isn't if it says more than what the value is, or if a derived method's proof takes it apart.
    fn is_named_sum(&self, place: Place<'a>, variant_count: usize) -> bool {
        variant_count > MOST_UNNAMED
            && !self.state.is_retested(place)
            && !self.compares_tags()
            && self.openings.around().is_empty()
    }

    pub(crate) fn may_name_a_sum(&self) -> bool {
        let is_large = |place: Place<'a>| self.variant_count(place) > MOST_UNNAMED;
        if self.function.coroutine().is_some() {
            return self.function.places().all().iter().any(|it| is_large(*it));
        }
        for point in self.function.body().points() {
            let may = match self.function.statement(point) {
                Statement::Switch(place, arms, _) => self.has_wide_arm(place, arms),
                Statement::Assign(_, Rvalue::VariantOf(place)) => is_large(place),
                Statement::Call(_, callee, _) => matches!(
                    self.function.callee(callee),
                    Callee::Function(it, _) if it.item().lang() == Some(LangItem::RawTag)
                ),
                _ => false,
            };
            if may {
                return true;
            }
        }
        false
    }

    /// Counting the one for all other variants.
    fn has_wide_arm(&self, place: Place<'a>, arms: Arms<'a>) -> bool {
        let mut are_left = vec![true; self.variant_count(place)];
        for arm in self.function.arms(arms) {
            let keys = self.function.keys(arm);
            if keys.len() > MOST_UNNAMED {
                return true;
            }
            for key in keys {
                if let Some(it) = are_left.get_mut(*key as usize) {
                    *it = false;
                }
            }
        }
        are_left.iter().filter(|it| **it).count() > MOST_UNNAMED
    }

    fn cite_plain(&self, suffix: &str) -> Expr<'a> {
        let name = format!("{}-{suffix}", self.name);
        self.at_generics(self.exprs.global(&self.modules.needs, &name))
    }

    /// That the place is one of these variants, and its proof from the rule's sum.
    pub(crate) fn named_variants(
        &mut self,
        place: Place<'a>,
        counts: Expr<'a>,
        variants: &[u32],
        fact: Expr<'a>,
    ) -> Option<(Expr<'a>, Expr<'a>)> {
        if !self.is_named_sum(place, variants.len()) {
            return None;
        }

        let (x, ty, mut keys) = (self.exprs, self.type_of(place), Vec::new());
        for variant in variants {
            keys.push(x.number(*variant));
        }
        let keys = x.list(&keys);
        let name = format!("variants-{}-{}", self.reader(&ty).number(), keys.number());
        let lemma = format!("{name}-lemma");
        if !self.has_declared(&name) {
            let (ends, model, value) = (x.common("ends"), x.fresh("model"), x.fresh("this-value"));
            let (case, decoded) = (x.fresh("case"), self.decode(&ty, x.bound(model)));
            let of_model = |term| Value {
                model: x.bound(model),
                typed: Typed::fixed(term),
            };
            let (mut of_any, mut premises) = (Vec::new(), Vec::new());
            let (mut claims, mut proofs) = (Vec::new(), Vec::new());
            for &variant in variants {
                let (any, read) = (of_model(x.bound(value)), of_model(decoded));
                of_any.push(self.one_variant(place, any, variant, x.unit()).0);
                premises.push(x.call("HasVariantAt", &[counts, any.model, x.number(variant)]));
                let (claim, proof) = self.one_variant(place, read, variant, x.bound(case));
                claims.push(claim);
                proofs.push(x.lambda(case, proof));
            }

            let sum = self.declare_plain(
                &name,
                Role::Abbreviation,
                x.pi(value, self.value_type(&ty), x.add(Node::UniverseOfBody)),
                x.lambda(value, x.as_written(any_of(x, of_any))),
            );
            let claim = x.arrow(any_of(x, premises), x.apply(sum, &[decoded]));
            let for_any = x.pi(model, x.library("Model"), claim);
            let proof = by_variant(x, &[counts, x.bound(model), keys], claims, &proofs).1;
            self.declare_inner(
                &lemma,
                Role::Lemma,
                x.pi(ends, x.library("Ends"), for_any),
                x.lambda(ends, x.lambda(model, proof)),
            );
        }

        let whole = self.value_at(place);
        let claim = Typed::apply(x, self.cite_plain(&name), &[whole.typed]);
        let proof = x.apply(self.cite_inner(&lemma), &[x.ends(), whole.model, fact]);
        Some((claim.term, claim.forward(x, proof)))
    }

    /// That the place is some variant and the number is that one's, and its proof from the rule's sum.
    pub(crate) fn numbered_ways(
        &mut self,
        place: Place<'a>,
        counts: Expr<'a>,
        numbered: Numbered<'_, 'a>,
        fact: Expr<'a>,
    ) -> (Expr<'a>, Expr<'a>) {
        let (x, ty, whole) = (self.exprs, self.type_of(place), self.value_at(place));
        if !self.is_named_sum(place, numbered.each.len()) {
            let (sum, proof) = self.each_way(place, whole, counts, numbered);
            return (sum, x.apply(proof, &[fact]));
        }

        let name = format!(
            "numbered-{}-{}-{}",
            self.reader(&ty).number(),
            numbered.ty.number(),
            x.list(numbered.each).number()
        );
        let lemma = format!("{name}-lemma");
        if !self.has_declared(&name) {
            let sum = self.declare_numbered(&name, place, counts, numbered);
            self.declare_numbering(&lemma, sum, place, counts, numbered);
        }

        let claim = Typed::apply(
            x,
            self.cite_plain(&name),
            &[whole.typed, Typed::fixed(numbered.number)],
        );
        let mut proof = x.apply(self.cite_inner(&lemma), &[x.ends(), whole.model]);
        if let Some(tag) = numbered.tag {
            proof = x.apply(proof, &[tag.made, tag.fact]);
        }
        (claim.term, claim.forward(x, x.apply(proof, &[fact])))
    }

    fn declare_numbered(
        &mut self,
        name: &str,
        place: Place<'a>,
        counts: Expr<'a>,
        numbered: Numbered<'_, 'a>,
    ) -> Expr<'a> {
        let (x, ty) = (self.exprs, self.type_of(place));
        let (value, number) = (x.fresh("this-value"), x.fresh("number"));
        let any = Value {
            typed: Typed::fixed(x.bound(value)),
            ..self.value_at(place)
        };
        let any_number = Numbered {
            number: x.bound(number),
            ..numbered
        };
        let sum = self.each_way(place, any, counts, any_number).0;
        let sort = x.pi(number, numbered.ty, x.add(Node::UniverseOfBody));
        self.declare_plain(
            name,
            Role::Abbreviation,
            x.pi(value, self.value_type(&ty), sort),
            x.lambda(value, x.lambda(number, x.as_written(sum))),
        )
    }

    fn declare_numbering(
        &mut self,
        name: &str,
        sum: Expr<'a>,
        place: Place<'a>,
        counts: Expr<'a>,
        mut numbered: Numbered<'_, 'a>,
    ) {
        let (x, ty, mut premises) = (self.exprs, self.type_of(place), Vec::new());
        let (ends, model) = (x.common("ends"), x.fresh("model"));
        let (made, fact) = (x.fresh("this-made"), x.fresh("fact"));
        let read = Value {
            model: x.bound(model),
            typed: Typed::fixed(self.decode(&ty, x.bound(model))),
        };
        for _ in numbered.each {
            let variant = x.number(count(premises.len()));
            premises.push(x.call("HasVariantAt", &[counts, read.model, variant]));
        }
        numbered.number = x.call("variant_number", &[read.model]);
        if let Some(tag) = &mut numbered.tag {
            (tag.made, tag.fact) = (x.bound(made), x.bound(fact));
            numbered.number = x.apply(tag.reader, &[tag.made]);
        }

        let shown = x.apply(sum, &[read.typed.term, numbered.number]);
        let mut claim = x.arrow(any_of(x, premises), shown);
        let mut proof = self.each_way(place, read, counts, numbered).1;
        if let Some(tag) = numbered.tag {
            let is_tag = x.apply(x.call("IsTagOf", &tag.about), &[read.model, tag.made]);
            claim = x.pi(made, x.library("Model"), x.pi(fact, is_tag, claim));
            proof = x.lambda(made, x.lambda(fact, proof));
        }
        let for_any = x.pi(model, x.library("Model"), claim);
        self.declare_inner(
            name,
            Role::Lemma,
            x.pi(ends, x.library("Ends"), for_any),
            x.lambda(ends, x.lambda(model, proof)),
        );
    }

    /// The sum written out, and a function to it from the rule's sum.
    fn each_way(
        &mut self,
        place: Place<'a>,
        whole: Value<'a>,
        counts: Expr<'a>,
        numbered: Numbered<'_, 'a>,
    ) -> (Expr<'a>, Expr<'a>) {
        let (x, case, is) = (
            self.exprs,
            self.exprs.fresh("case"),
            self.exprs.common("value-is"),
        );
        let (mut claims, mut proofs) = (Vec::new(), Vec::new());
        for &own in numbered.each {
            let variant = count(claims.len());
            let arm = x.fresh(&format!("in-{}", self.variant_name(place, variant)));
            let (claim, proof) = self.one_variant(place, whole, variant, x.bound(case));
            let equation = x.call("Equal", &[numbered.ty, numbered.number, own]);
            claims.push(x.record(Braces::Telescope, &[(arm, claim), (is, equation)]));

            let has_number = match numbered.tag {
                Some(tag) => {
                    let lemma = x.apply(x.call("tag_of_variant", &tag.about), &[whole.model]);
                    let facts = [tag.made, x.number(variant), tag.fact, x.bound(case)];
                    x.apply(tag.reader, &[x.on(x.apply(lemma, &facts))])
                }
                None => x.call("variant_number", &[x.on(x.bound(case))]),
            };
            let both = x.record(Braces::Value, &[(arm, proof), (is, x.along(has_number))]);
            proofs.push(x.lambda(case, both));
        }
        let all = x.list(&every_tag(x, claims.len() as u64));
        by_variant(x, &[counts, whole.model, all], claims, &proofs)
    }
}
