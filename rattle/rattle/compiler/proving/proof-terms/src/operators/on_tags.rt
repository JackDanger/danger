// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The cast and the addition that turn a tag into a discriminant. They have no name and no goal, since each
//! variant's discriminant fits its type.

use super::{Input, Operator, is_signed};
use crate::builder::Builder;
use crate::flow::tags::{every_tag, for_each_tag};
use crate::ownership::values::Typed;
use crate::terms::expr::{Expr, Node};
use types::{IntTy, Scalar};

impl<'a> Builder<'a> {
    pub(super) fn holds_of_tag(
        &self,
        first: Input<'a>,
        operator: Operator<'a>,
        to: Scalar,
    ) -> Option<Expr<'a>> {
        let (x, value, mut proofs) = (self.exprs, first.value.term, Vec::new());
        let tag = self
            .argument_of(value, "integer_of_natural")
            .unwrap_or(value);
        let (limit, is_below) = self.range_of_tag(tag)?;
        for number in &every_tag(x, limit) {
            proofs.push(self.by_computing(self.fits_at(*number, operator, to))?);
        }

        let any = x.fresh("tag");
        let claim = x.lambda(any, self.fits_at(x.bound(any), operator, to));
        Some(x.apply(for_each_tag(x, claim, &proofs), &[tag, is_below]))
    }

    /// A tag that was read as a narrower integer says that it fits 32 bits.
    pub(super) fn holds_of_raw_tag(
        &self,
        first: Input<'a>,
        to: Scalar,
        computed: Typed<'a>,
    ) -> Option<Expr<'a>> {
        let x = self.exprs;
        let (Node::Known(entry, _), Scalar::Int(IntTy::Isize)) = (x.node(first.value.term), to)
        else {
            return None;
        };
        let fits = self.asked.parts.of(entry).get(1)?;
        if fits.ty != x.call("FitsWord", &[computed.term]) {
            return None;
        }
        let (range, _) = x.split(self.in_range(to, computed).term, "InRange")?;
        let Node::Apply(sort, _) = x.node(range) else {
            return None;
        };
        let target = self.argument_of(sort, "sort_of")?;
        Some(x.call("literal_is_isize", &[target, computed.term, fits.term]))
    }

    fn fits_at(&self, mut value: Expr<'a>, operator: Operator<'a>, to: Scalar) -> Expr<'a> {
        let (x, mut add) = (self.exprs, "natural_add");
        if is_signed(to) {
            (value, add) = (x.call("integer_of_natural", &[value]), "integer_add");
        }
        if let Operator::Binary(_, offset) = operator {
            value = x.call(add, &[value, offset.value.term]);
        }
        self.in_range(to, Typed::fixed(value)).term
    }
}
