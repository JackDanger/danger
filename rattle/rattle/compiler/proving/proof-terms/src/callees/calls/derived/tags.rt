// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What an enum's derived method learns from the tags that it reads.

use super::{Fact, Method, Path};
use crate::Role;
use crate::builder::Builder;
use crate::flow::tags::for_each_tag;
use crate::handles::Place;
use crate::ownership::values::Typed;
use crate::terms::expr::{Expr, Exprs, count};
use crate::terms::instances::Type;

impl<'a> Builder<'a> {
    /// In a derived method, core's claim that the value has this tag, and its proof.
    ///
    /// An author says how a model gives the variant. That may not compute, so it is left to the answers.
    pub(crate) fn has_derived_tag(
        &mut self,
        place: Place<'a>,
        counts: Expr<'a>,
        tag: Expr<'a>,
        is_tagged: Expr<'a>,
    ) -> Option<(Typed<'a>, Expr<'a>)> {
        if self.has_model(self.named_at(place)) {
            return None;
        }
        let (x, method) = (self.exprs, self.derived_method(self.exprs.unit())?);
        let (ty, whole) = (self.type_of(place), self.value_at(place));
        if !self.has_declared("tags") {
            self.declare_tags(&method, &ty, counts);
        }

        let layer = match method.unfolded {
            Some(it) => Typed::apply(x, x.field(it, "view"), &[whole.typed]),
            None => whole.typed,
        };
        let claim = Typed::apply(
            x,
            method.of_tags("HasTag", &[]),
            &[layer, Typed::fixed(tag)],
        );
        let lemma = x.apply(self.cite_inner("tags"), &[x.ends(), whole.model, tag]);
        let facts = [
            x.field(is_tagged, "in_range"),
            x.field(is_tagged, "has_variant"),
        ];
        Some((claim, x.apply(lemma, &facts)))
    }

    pub(crate) fn compares_tags(&self) -> bool {
        self.derived_method(self.exprs.unit()).is_some()
    }

    /// The one lemma that goes through every variant.
    fn declare_tags(&mut self, method: &Method<'a>, ty: &Type<'a>, counts: Expr<'a>) {
        let (x, ends) = (self.exprs, self.exprs.common("ends"));
        let (model, tag, case) = (x.fresh("model"), x.fresh("tag"), x.fresh("case"));
        let value = method.layer(self.decode(ty, x.bound(model)));
        let claim = x.arrow(
            x.call("HasVariantAt", &[counts, x.bound(model), x.bound(tag)]),
            method.of_tags("HasTag", &[value, x.bound(tag)]),
        );

        let is_variant = method.of_layers(self.decodes_to_fields(
            ty,
            x.bound(model),
            x.bound(case),
        ));
        let in_each = x.lambda(
            case,
            method.of_tags("has_tag", &[is_variant, x.refl(), x.refl()]),
        );
        let proofs = vec![in_each; method.variants.len()];
        let proof = for_each_tag(x, x.lambda(tag, claim), &proofs);

        let limit = x.number(count(proofs.len()));
        let in_range = x.call("NaturalLess", &[x.bound(tag), limit]);
        let for_any = x.pi(tag, x.library("Natural"), x.arrow(in_range, claim));
        self.declare_inner(
            "tags",
            Role::Lemma,
            x.pi(
                ends,
                x.library("Ends"),
                x.pi(model, x.library("Model"), for_any),
            ),
            x.lambda(ends, x.lambda(model, proof)),
        );
    }
}

impl<'a> Method<'a> {
    pub(super) fn of_tags(&self, name: &str, arguments: &[Expr<'a>]) -> Expr<'a> {
        self.x.apply(self.lemma(name, &self.numbering), arguments)
    }

    /// Of a comparison whose first test is whether the tags are equal. With no test, it returned that.
    pub(super) fn after_tags(&self, path: &Path<'a>, mut tests: Vec<Fact<'a>>) -> Option<Expr<'a>> {
        let &[(a, of_left), (b, of_right)] = path.tags.as_slice() else {
            return None;
        };
        let (x, first) = (self.x, tests.pop());
        let test = match &first {
            Some(it) => it.term,
            None => x.the("this-test"),
        };
        let (mut a, mut b, mut same, mut other) = (a, b, test, test);
        if let [left, right] = path.raw_tags.as_slice() {
            let (tags, _) = x.split(left.tells_type, "Tells")?;
            let both = [tags, left.is_tag, right.is_tag];
            same = x.apply(
                x.call("same_position", &both),
                &[left.tells, right.tells, test],
            );
            other = x.apply(x.call("other_position", &both), &[test]);
            (a, b) = (left.value, right.value);
        }
        let tied = self.of_tags("same_tag", &[of_left, of_right, same]);
        let apart = self.of_tags("other_tag", &[of_left, of_right, other]);
        match first {
            Some(it) if self.head(it.ty).ends_with("Equal") => self.if_tied(path, tied, tests),
            Some(_) => self.if_apart(path, apart, tests.pop()),
            None => {
                let (left, right) = (self.layer(self.left), self.layer(self.right));
                let lemma = self.lemma("by_test", &[self.steps, left, right, a, b]);
                let cases = [
                    x.function(&["this-test"], test),
                    x.function(&["this-test"], self.if_tied(path, tied, tests)?),
                    x.function(&["this-test"], self.if_apart(path, apart, None)?),
                ];
                Some(x.apply(lemma, &cases))
            }
        }
    }

    fn if_tied(&self, path: &Path<'a>, tied: Expr<'a>, tests: Vec<Fact<'a>>) -> Option<Expr<'a>> {
        Some(self.lemma(
            "same_rank",
            &[self.steps, tied, self.after_ranks(path, tests)?],
        ))
    }

    /// An ordering goes on to test whether the first rank is less.
    fn if_apart(
        &self,
        path: &Path<'a>,
        apart: Expr<'a>,
        test: Option<Fact<'a>>,
    ) -> Option<Expr<'a>> {
        let stops = self.x.function(&["_"], self.x.refl());
        let Some(test) = test else {
            return Some(self.lemma("either_rank", &[self.steps, apart, stops, stops]));
        };

        let (left, right) = (self.rank_in(path, 0)?, self.rank_in(path, 1)?);
        let ranks = if self.head(test.ty).ends_with("Less") {
            self.lemma("earlier_rank", &[self.steps, left, right, test.term])
        } else {
            self.lemma("later_rank", &[self.steps, apart, left, right, test.term])
        };
        Some(self.lemma("other_rank", &[self.steps, ranks, stops]))
    }

    /// The method computes ranks only if they aren't the tags.
    fn rank_in(&self, path: &Path<'a>, side: usize) -> Option<Expr<'a>> {
        match path.ranks.get(side) {
            Some(it) => Some(*it),
            None => Some(self.lemma("tag_is_rank", &[self.steps, path.tags.get(side)?.1])),
        }
    }
}

/// The tag of each rank, and the rank of each tag. Both are empty if those are the same.
pub(super) fn numberings<'a>(x: &'a Exprs, positions: &[u32]) -> [Expr<'a>; 2] {
    let (mut tags, mut ranks) = (Vec::new(), vec![x.number(0); positions.len()]);
    let mut is_in_order = true;
    for &position in positions {
        let rank = count(tags.len());
        is_in_order &= rank == position;
        tags.push(x.number(position));
        if let Some(it) = ranks.get_mut(position as usize) {
            *it = x.number(rank);
        }
    }
    if is_in_order {
        return [x.list(&[]), x.list(&[])];
    }
    [x.list(&tags), x.list(&ranks)]
}
