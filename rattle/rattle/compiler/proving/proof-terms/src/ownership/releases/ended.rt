// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a type's law says of a value, once its `&mut`s have ended.

use super::{Named, Variant, as_unique};
use crate::builder::Builder;
use crate::ownership::values::Typed;
use crate::terms::expr::{Binder, Expr};
use crate::terms::forms::Form;
use crate::terms::instances::Type;
use crate::walks::{Fold, Visit};

#[derive(Drop)]
enum End<'a> {
    Value(Type<'a>, Typed<'a>),
    Variant(Variant<'a, Typed<'a>>),
}

/// What is said of the fields from `first` on.
#[derive(Drop)]
struct LaterFields<'a> {
    variant: Variant<'a, Typed<'a>>,
    first: usize,
    pairs: Binder<'a>,
    all: Typed<'a>,
    types: Expr<'a>,
}

#[derive(Drop)]
enum Ending<'a> {
    Variants,
    Field(LaterFields<'a>, Type<'a>),
    /// What stands for an element, its type, and the array.
    Elements(Binder<'a>, Expr<'a>, Typed<'a>),
}

impl<'a> Builder<'a> {
    pub(crate) fn ended(
        &mut self,
        ty: &Type<'a>,
        ending: &[Expr<'a>],
        value: Typed<'a>,
    ) -> Typed<'a> {
        let named = self.name_repeated(ty, ending);
        self.ended_with(ty, ending, value, &named)
    }

    /// It cites these for their types.
    pub(super) fn ended_with(
        &mut self,
        ty: &Type<'a>,
        ending: &[Expr<'a>],
        value: Typed<'a>,
        named: &[Named<'a>],
    ) -> Typed<'a> {
        let (x, mut fold) = (self.exprs, Fold::new());
        let (listed, mut visit) = (x.list(ending), Visit::Enter(End::Value(ty.clone(), value)));
        loop {
            visit = match visit {
                Visit::Enter(End::Value(ty, value))
                    if let Some(ended) = self.name_among(named, &ty, listed) => fold.value(
                    Typed::apply(x, ended, &[value]),
                ),
                Visit::Enter(End::Value(ty, value)) => self.enter_end(
                    &mut fold, &ty, ending, value,
                ),
                Visit::Leave(Ending::Variants, variants) => {
                    let mut claim = Typed::fixed(x.library("Never"));
                    for this in variants {
                        claim = Typed::apply(x, x.library("Either"), &[this, claim]);
                    }
                    fold.value(claim)
                }
                Visit::Enter(End::Variant(variant)) => {
                    let none = LaterFields {
                        first: variant.fields.len(),
                        variant,
                        pairs: x.fresh("fields"),
                        all: Typed::fixed(x.library("Trivial")),
                        types: x.library("NoFields"),
                    };
                    self.end_earlier_field(&mut fold, none)
                }
                Visit::Leave(Ending::Field(mut later, field), mut both) => {
                    both.push(later.all);
                    later.all = Typed::apply(x, x.library("Both"), &both);
                    later.types = x.call("Both", &[self.value_type(&field), later.types]);
                    self.end_earlier_field(&mut fold, later)
                }
                Visit::Leave(Ending::Elements(item, element, all), only) => {
                    let mut each = x.call("ItemsEnded", &[element]);
                    for claim in only {
                        each = x.apply(each, &[x.lambda(item, claim.term)]);
                    }
                    fold.value(Typed::apply(x, each, &[all]))
                }
                Visit::Done(claim) => return claim,
            };
        }
    }

    fn enter_end(
        &mut self,
        fold: &mut Fold<End<'a>, Ending<'a>, Typed<'a>>,
        ty: &Type<'a>,
        ending: &[Expr<'a>],
        value: Typed<'a>,
    ) -> Visit<End<'a>, Ending<'a>, Typed<'a>> {
        let x = self.exprs;
        if !self.has_mut(ty, ending) {
            return fold.value(Typed::fixed(x.library("Trivial")));
        }
        if let Some(it) = as_unique(ty) {
            let part = self.value_type(&it.target);
            let referent = if self.slice_access(ty.named).is_some() {
                x.call("ListOf", &[part])
            } else {
                part
            };
            let same = self.equation(referent, value.field(x, "new"), value.field(x, "old"));
            return fold.value(same.raised(x));
        }

        if let Form::Array { element, .. } = ty.form() {
            let item = x.fresh("this-item");
            let each = vec![End::Value(element.clone(), Typed::fixed(x.bound(item)))];
            return fold.after(
                each,
                Ending::Elements(item, self.value_type(element), value),
            );
        }

        let mut variants = Vec::new();
        for variant in self.variants_with(ty, value) {
            if !self.has_constructors(ty.named) {
                return Visit::Enter(End::Variant(variant));
            }
            variants.push(End::Variant(variant));
        }
        fold.after(variants, Ending::Variants)
    }

    fn end_earlier_field(
        &self,
        fold: &mut Fold<End<'a>, Ending<'a>, Typed<'a>>,
        mut later: LaterFields<'a>,
    ) -> Visit<End<'a>, Ending<'a>, Typed<'a>> {
        let (x, it, pairs) = (self.exprs, &later.variant, later.pairs);
        if let Some(index) = later.first.checked_sub(1)
            && let Some(field) = it.fields.get(index).cloned()
        {
            let part = if self.has_constructors(it.ty.named) {
                Typed::fixed(self.listed_part(x.bound(pairs), index))
            } else {
                self.member(&it.ty, it.whole, index)
            };
            later.first = index;
            let next = End::Value(field.clone(), part);
            return fold.after(vec![next], Ending::Field(later, field));
        }
        if !self.has_constructors(it.ty.named) {
            return fold.value(later.all);
        }

        let is_built = self.equation(
            self.value_type(&it.ty),
            it.whole,
            Typed::fixed(self.built(&it.ty, it.number, it.fields.len(), x.bound(pairs))),
        );
        let is_built = Typed {
            term: x.lambda(pairs, is_built.term),
            path: x.lambda(pairs, is_built.path),
        };
        fold.value(Typed::apply(
            x,
            x.call("SomeFields", &[later.types]),
            &[is_built, Typed::fixed(x.lambda(pairs, later.all.term))],
        ))
    }
}
