// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Opening another crate's struct that has private fields.
//!
//! We know only their names. The logic knows their types too, so each gets a row with no laws to speak of.

use crate::builder::Builder;
use crate::certificate::laws::Described;
use crate::handles::Place;
use crate::ownership::values::Typed;
use crate::terms::expr::{Expr, count};
use crate::terms::instances::Type;
use base::Name;
use types::Head;

impl<'a> Builder<'a> {
    pub(crate) fn private_fields(&self, head: Head) -> &'a [Name] {
        match head {
            Head::Named(id) => self.plan.summaries().private_fields(id),
            _ => &[],
        }
    }

    /// Goals have a struct's fields only if its value is a record of them.
    pub(crate) fn is_closed_to_us(&self, place: Place<'a>) -> bool {
        let head = self.named_at(place);
        let is_known =
            matches!(head.get(), Head::Named(id) if self.plan.summaries().knows_private_fields(id));
        self.has_hidden_fields(head) && (self.has_constructors(head) || !is_known)
    }

    /// Each has all of the struct's lifetimes. `schemes` has those of the public fields.
    pub(crate) fn add_private_schemes(&mut self, whole: &Type<'a>, schemes: &mut Vec<Expr<'a>>) {
        let (x, mut positions) = (self.exprs, Vec::new());
        for lifetime in &self.all_lifetimes(whole) {
            positions.push(self.position_of(*lifetime));
        }

        for _ in self.private_fields(whole.head) {
            let number = self.add_private_row(whole, count(schemes.len()));
            schemes.push(x.call("scheme", &[x.number(number), x.list(&positions)]));
        }
    }

    pub(crate) fn private_type_name(&self, whole: &Type<'a>, index: u32) -> Expr<'a> {
        let x = self.exprs;
        x.call(
            "type_of_field",
            &[
                x.the("declarations"),
                self.description(whole),
                self.type_name(whole),
                x.number(index),
            ],
        )
    }

    /// None of its lifetimes may vary.
    pub(crate) fn describe_private(&self, whole: &Type<'a>, index: u32) -> Described<'a> {
        let (x, mut rest) = (self.exprs, self.exprs.the("varies"));
        let (mut variances, mut sources, mut moving) = (Vec::new(), Vec::new(), Vec::new());
        for (position, lifetime) in self.all_lifetimes(whole).into_iter().enumerate() {
            variances.push(x.library("unvarying"));
            sources.push((lifetime, self.at_position("from", position)));
            moving.push((lifetime, x.on(x.field(rest, "0"))));
            rest = x.field(rest, "1");
        }

        let (from, between) = (
            self.private_type_name(&self.with_lifetimes(whole, &sources), index),
            self.private_type_name(&self.with_lifetimes(whole, &moving), index),
        );
        let is_subtype = Typed {
            term: x.call("Subtype", &[from, from]),
            path: x.call("Subtype", &[from, between]),
        };
        let subtypes = is_subtype.forward(x, x.call("sub_refl", &[from]));

        let name = x.function(&["regions"], self.private_type_name(whole, index));
        Described {
            info: x.call("unnamed_type", &[x.list(&variances)]),
            meaning: x.call("type_meaning", &[name]),
            laws: x.call(
                "unseen_laws",
                &[
                    x.list(&variances),
                    name,
                    x.constantly(x.refl()),
                    x.function(&["from", "to", "varies"], subtypes),
                ],
            ),
        }
    }

    /// A struct with these public fields, and the private ones of `old`.
    pub(crate) fn struct_like(
        &self,
        place: Place<'a>,
        old: Typed<'a>,
        fields: &[Typed<'a>],
    ) -> Typed<'a> {
        let (x, private) = (self.exprs, self.private_fields(self.head_of(place)));
        if private.is_empty() {
            return self.struct_of(place, fields);
        }

        let mut named = Vec::new();
        for (index, field) in fields.iter().enumerate() {
            named.push((self.field_name(place, 0, count(index)), *field));
        }
        for name in private {
            named.push((String::from(name.as_str()), old.field(x, name.as_str())));
        }
        Typed::record(x, &named)
    }

    pub(crate) fn differ_in_private(&self, place: Place<'a>, values: &[Typed<'a>]) -> bool {
        let (x, [first, others @ ..]) = (self.exprs, values) else {
            return false;
        };
        for name in self.private_fields(self.head_of(place)) {
            for other in others {
                if x.field(other.term, name.as_str()) != x.field(first.term, name.as_str()) {
                    return true;
                }
            }
        }
        false
    }
}
