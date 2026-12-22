// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An enum's tag as a number, which its cast and its derives read.

use crate::Unsupported;
use crate::builder::{Builder, State};
use crate::certificate::cuts::carry;
use crate::certificate::known::Entry;
use crate::flow::variant_sums::Numbered;
use crate::handles::{Place, Variable};
use crate::ownership::values::Value;
use crate::terms::expr::{Expr, Exprs, Node, count};
use crate::terms::instances::Type;

/// A tag that has been read, of an enum that has fields.
#[derive(Clone, Copy)]
pub(crate) struct KnownTag<'a> {
    place: Place<'a>,
    /// Each variant's number of fields.
    counts: Expr<'a>,
    number: Expr<'a>,
    /// That the place's model is the variant with that number.
    proof: Expr<'a>,
}

pub(crate) fn every_tag<'a>(x: &'a Exprs, variant_count: u64) -> Vec<Expr<'a>> {
    let mut all = Vec::new();
    for tag in 0..variant_count {
        all.push(x.add(Node::Number(tag)));
    }
    all
}

/// From a proof of `claim` at each tag, a function that gives it for any number below their count.
pub(crate) fn for_each_tag<'a>(x: &'a Exprs, claim: Expr<'a>, proofs: &[Expr<'a>]) -> Expr<'a> {
    let all = x.list(&every_tag(x, proofs.len() as u64));
    let (length, each) = (x.number(count(proofs.len())), x.nested(proofs, x.unit()));
    x.call("for_each_tag", &[length, all, x.refl(), claim, each])
}

impl<'a> State<'a> {
    fn tag_numbered(&self, number: Expr<'a>) -> Option<KnownTag<'a>> {
        for it in &self.tags {
            if it.number == number {
                return Some(*it);
            }
        }
        None
    }

    pub(crate) fn forget_tags(&mut self, place: Place<'a>) {
        let indices = &self.indices;
        self.tags.retain(|it| {
            !indices.contains(place, it.place) && !indices.depends_on(it.place, place)
        });
    }

    /// Keeps those that another way into a join has too.
    pub(crate) fn widen_tags(&mut self, other: &State<'a>) {
        self.tags
            .retain(|it| other.tag_numbered(it.number).is_some());
    }
}

impl<'a> Builder<'a> {
    /// Goals get its `value` and `range`, and then how it goes with the enum.
    pub(crate) fn read_variant(
        &mut self,
        variable: Variable<'a>,
        ty: &Type<'a>,
        place: Place<'a>,
        name: &str,
    ) -> Result<Value<'a>, Unsupported> {
        let (counts, is_tagged) = self.read_tag(self.local_of(variable), place)?;
        Ok(self.describe_variant(ty, place, name, counts, is_tagged))
    }

    pub(crate) fn describe_variant(
        &mut self,
        ty: &Type<'a>,
        place: Place<'a>,
        name: &str,
        counts: Expr<'a>,
        is_tagged: Expr<'a>,
    ) -> Value<'a> {
        let (x, whole) = (self.exprs, self.value_at(place).model);
        let entry = self.begin_entry(name);
        let model = x.call("number", &[x.call("variant_number", &[whole])]);
        let value = self.add_unknown(entry, "value", ty, model);
        let (number, limit) = (value.typed.term, x.number(count(self.variant_count(place))));
        let in_range = x.call("NaturalLess", &[number, limit]);
        self.add_part(entry, "range", in_range, x.field(is_tagged, "in_range"));

        if let Some((claim, proof)) = self.has_derived_tag(place, counts, number, is_tagged) {
            self.add_fact(entry, "has_tag", claim, proof);
        } else {
            let each = every_tag(x, self.variant_count(place) as u64);
            let numbered = Numbered {
                number,
                ty: x.library("Natural"),
                each: &each,
                tag: None,
            };
            self.add_ways(entry, place, counts, is_tagged, numbered);
        }

        if self.has_payloads(place) {
            self.state.tags.push(KnownTag {
                place,
                counts,
                number,
                proof: x.field(is_tagged, "has_variant"),
            });
        }
        value
    }

    fn has_payloads(&self, place: Place<'a>) -> bool {
        for variant in 0..count(self.variant_count(place)) {
            if self.field_count(place, variant) > 0 {
                return true;
            }
        }
        false
    }

    /// The sum that a `match` would leave, if it had an arm for each variant.
    pub(crate) fn add_ways(
        &mut self,
        entry: Entry<'a>,
        place: Place<'a>,
        counts: Expr<'a>,
        is_tagged: Expr<'a>,
        numbered: Numbered<'_, 'a>,
    ) {
        let (x, model) = (self.exprs, self.value_at(place).model);
        let all = x.list(&every_tag(x, numbered.each.len() as u64));
        let is_rest = x.call("is_unlisted", &[counts, x.list(&[]), all, x.refl()]);
        let is_one = x.apply(is_rest, &[model, is_tagged, x.unit()]);
        let (sum, proof) = self.numbered_ways(place, counts, numbered, is_one);
        self.add_part(entry, "branch", sum, proof);
    }

    pub(crate) fn variant_name(&self, place: Place<'a>, variant: u32) -> &'a str {
        match self.definition(self.named_at(place)) {
            Some(it) if let Some(found) = it.variants().get(variant as usize) => found.name(),
            _ => "",
        }
    }

    /// The count of variants, and that the tag is below it.
    pub(crate) fn range_of_tag(&self, number: Expr<'a>) -> Option<(u64, Expr<'a>)> {
        let x = self.exprs;
        let Node::Known(entry, _) = x.node(number) else {
            return None;
        };
        let range = self.asked.parts.of(entry).get(1)?;
        match x.node(x.split(range.ty, "NaturalLess")?.1) {
            Node::Number(limit) => Some((limit, range.term)),
            _ => None,
        }
    }

    // Equal tags

    /// An enum whose tag was found equal to this one's, and that it is the variant too. `fact` says that of this one.
    pub(crate) fn same_variant(
        &self,
        place: Place<'a>,
        variant: u32,
        fact: Expr<'a>,
    ) -> Option<(Place<'a>, Expr<'a>)> {
        let [own, other] = self.state.tags.as_slice() else {
            return None;
        };
        if own.place != place {
            return None;
        }

        let x = self.exprs;
        let equation = x.call("Equal", &[x.library("Natural"), own.number, other.number]);
        let (model, other_model) = (self.value_at(place).model, self.value_at(other.place).model);
        let lemma = x.call("same_variant", &[own.counts, model, other_model]);
        let at = x.apply(lemma, &[own.number, other.number, x.number(variant)]);
        let facts = [own.proof, other.proof, self.find_fact(equation)?, fact];
        Some((other.place, x.apply(at, &facts)))
    }

    fn find_fact(&self, claim: Expr<'a>) -> Option<Expr<'a>> {
        for entry in &self.state.entries() {
            for part in self.asked.parts.of(*entry) {
                if part.ty == claim {
                    return Some(part.term);
                }
            }
        }
        None
    }

    // Cuts

    pub(crate) fn restate_tags(&mut self, ties: &mut Vec<Expr<'a>>) {
        let (x, mut tags) = (self.exprs, Vec::new());
        for it in &self.state.tags {
            let model = self.value_at(it.place).model;
            let claim = x.call("HasVariantAt", &[it.counts, model, it.number]);
            let proof = carry(x, claim, ties);
            tags.push(KnownTag { proof, ..*it });
        }
        self.state.tags = tags;
    }

    pub(crate) fn arrive_with_tags(&self, target: &State<'a>, ties: &mut Vec<Expr<'a>>) {
        for wanted in &target.tags {
            ties.push(match self.state.tag_numbered(wanted.number) {
                Some(found) => found.proof,
                None => self
                    .lost("a tag that one of the paths to here doesn't know")
                    .term,
            });
        }
    }
}
