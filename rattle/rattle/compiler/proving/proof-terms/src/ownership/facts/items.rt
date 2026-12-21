// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A slice's length is a `usize`, and a sequence has each fact of its elements as an `EachItem`.

use super::{Fact, Part, half};
use crate::builder::Builder;
use crate::ownership::values::Typed;
use crate::terms::expr::{Expr, Exprs};
use crate::terms::instances::Type;
use types::{IntTy, Scalar};

/// How a fact about every element follows from the checker's.
#[derive(Clone, Copy)]
pub(super) struct ForEach<'a> {
    lemma: Expr<'a>,
    /// The proof for one element, from its facts.
    of_one: Expr<'a>,
}

impl<'a> Fact<'a> {
    /// From the checker's fact.
    pub(super) fn proof(&self, x: &'a Exprs, all: Expr<'a>) -> Expr<'a> {
        let mut proof = all;
        for is_second in &self.position {
            proof = x.field(proof, if *is_second { "1" } else { "0" });
        }
        match (self.for_each, self.by_variant) {
            (Some(it), _) => x.apply(it.lemma, &[proof, it.of_one]),
            (None, Some(it)) => it.proof(x, proof),
            (None, None) => proof,
        }
    }
}

impl<'a> Typed<'a> {
    pub(super) fn as_written(self, x: &'a Exprs) -> Self {
        Typed {
            term: x.as_written(self.term),
            path: x.as_written(self.path),
        }
    }

    /// A claim, as it is said of decoded models.
    pub(crate) fn of_models(self, x: &'a Exprs) -> Expr<'a> {
        if self.path == self.term {
            self.term
        } else {
            x.call("StartOf", &[x.along(self.path)])
        }
    }

    pub(super) fn of_item(self, x: &'a Exprs) -> Self {
        Typed {
            term: x.function(&["item"], self.term),
            path: x.function(&["item"], self.path),
        }
    }
}

impl<'a> Part<'a> {
    /// The list in a slice. As an array's, its facts are its length's and then its elements'.
    pub(super) fn elements(&self, x: &'a Exprs, is_mut: bool) -> Part<'a> {
        let (field, position) = if is_mut {
            ("old", half(&self.position, true))
        } else {
            ("now", self.position.clone())
        };
        Part::new(
            &self.ty,
            self.value.field(x, field),
            self.name.clone(),
            position,
        )
    }
}

impl<'a> Builder<'a> {
    pub(super) fn slice_facts(
        &self,
        slice: &Part<'a>,
        is_mut: bool,
        element: &Type<'a>,
        is_short: bool,
    ) -> Vec<Fact<'a>> {
        let (x, mut facts) = (self.exprs, Vec::new());
        if is_mut && self.is_named(slice.value.term) {
            facts.push(self.last_length(slice, element, half(&slice.position, false)));
        }

        let list = slice.elements(x, is_mut);
        if self.state.machine.is_some() && self.is_named(list.value.term) {
            let mut length = self.length_of(element, list.value);
            if is_short {
                let two = Typed::fixed(x.number(2));
                length = Typed::apply(x, x.library("natural_mul"), &[two, length]);
            }
            let claim = self.in_range(Scalar::Int(IntTy::Usize), length).raised(x);
            let name = format!("{}-length", slice.name);
            facts.push(Fact::new(name, claim, half(&list.position, false)));
        }
        facts
    }

    pub(super) fn last_length(
        &self,
        slice: &Part<'a>,
        element: &Type<'a>,
        position: Vec<bool>,
    ) -> Fact<'a> {
        let (x, value) = (self.exprs, slice.value);
        let claim = self.equally_long(element, value.field(x, "new"), value.field(x, "old"));
        Fact::new(
            format!("{}-last_length", slice.name),
            claim.raised(x),
            position,
        )
    }

    /// One part that stands for all of the list's elements, unless the list was computed.
    pub(super) fn any_item(&self, list: &Part<'a>, element: &Type<'a>) -> Vec<Part<'a>> {
        if !self.is_named(list.value.term) {
            return Vec::new();
        }
        vec![Part::item(
            self.exprs,
            element,
            format!("{}-items", list.name)
        )]
    }

    /// Turns facts about `item` into ones about the list.
    pub(super) fn for_each_item(
        &self,
        list: &Part<'a>,
        element: &Type<'a>,
        facts: Vec<Fact<'a>>,
    ) -> Vec<Fact<'a>> {
        let mut all = Vec::new();
        for mut fact in facts {
            let holds = fact.claim.as_written(self.exprs);
            fact.for_each = Some(self.by_their_type(element, &fact, holds));
            fact.claim = self.each_has(element, holds, list.value);
            fact.position = half(&list.position, true);
            all.push(fact);
        }
        all
    }

    fn each_has(&self, element: &Type<'a>, holds: Typed<'a>, list: Typed<'a>) -> Typed<'a> {
        let x = self.exprs;
        let each = x.call("EachItem", &[self.value_type(element)]);
        Typed::apply(x, each, &[holds.of_item(x), list])
    }

    fn by_their_type(&self, element: &Type<'a>, fact: &Fact<'a>, holds: Typed<'a>) -> ForEach<'a> {
        let x = self.exprs;
        let about = [
            self.value_type(element),
            x.function(&["item"], holds.of_models(x)),
            self.decoder(element),
        ];
        let proof = x.convert(fact.claim.term, fact.proof(x, x.the("holds")), false);
        ForEach {
            lemma: x.call("by_their_type", &about),
            of_one: x.function(&["model", "holds"], proof),
        }
    }
}
