// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a call adds when its method takes `self` out of a `Box<dyn>`: the library then frees the box.

use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::alive::UNKNOWN;
use crate::callees::bounds::Called;
use crate::items::Callable;
use crate::terms::expr::Expr;
use crate::terms::forms::Form;
use crate::terms::instances::Type;
use goals::{Offer, Reach, Use};
use statements::Library;
use types::LangItem;

/// The library's `free`, and how this function reaches it.
#[derive(Clone, Copy)]
pub(crate) struct Freeing<'a> {
    pub(crate) function: Callable<'a>,
    reach: Reach,
}

impl<'a> Builder<'a> {
    /// It is `None` unless the type is a `Box<dyn>`, in a function that empties one.
    pub(crate) fn freeing(&self, pointer: &Type<'a>) -> Option<Freeing<'a>> {
        if !matches!(pointer.form(), Form::BoxedObject(_)) {
            return None;
        }

        let free = self.plan.items().lang(LangItem::DynFree)?;
        for it in self.planned.uses() {
            if let Use::Calls(id, Offer::Rows, reach, _) = *it
                && id == free
            {
                let function = self.mentioned.callable(self.plan.callee(id)?.function)?;
                return Some(Freeing { function, reach });
            }
        }
        None
    }

    /// What the library of this `free` shows of its boxes.
    pub(crate) fn boxes_lemma(&self, free: Callable<'a>) -> Expr<'a> {
        let library = Library::Specs.path(free.seen.item().path().first());
        self.exprs
            .global(&library.child("Lemmas").child("Objects"), "boxes")
    }

    pub(crate) fn box_pointer(&mut self, pointer: &Type<'a>, freeing: Freeing<'a>) -> Expr<'a> {
        let (x, boxes) = (self.exprs, self.boxes_lemma(freeing.function));
        x.call(
            "box_pointer",
            &[
                self.own_givens(),
                self.type_name(pointer),
                x.field(boxes, "may_free"),
                x.field(boxes, "laws"),
                x.refl(),
            ],
        )
    }

    /// The checker's `IsBox`, from the library's lemma `boxes`.
    pub(crate) fn is_a_box(
        &mut self,
        pointer: &Type<'a>,
        freeing: Freeing<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        let (x, givens, function) = (self.exprs, self.own_givens(), freeing.function);
        let may_free = if freeing.reach == Reach::Partial {
            x.call("free_is_partial", &[givens, self.never_total()])
        } else {
            x.call("free_is_lower", &[givens])
        };

        let mut found = Vec::new();
        for local in self.plan.summaries().asked_by(function.id()) {
            let Some(proof) = self.alive_at_entry(local) else {
                return self.unsupported(UNKNOWN);
            };
            found.push(x.call("free_finds", &[givens, x.call("alive_for_calls", &[proof])]));
        }

        let called = Called {
            function,
            lifetimes: Vec::new(),
            arguments: Vec::new(),
            bound: None,
        };
        Ok(x.call(
            "is_a_box",
            &[
                givens,
                self.type_name(pointer),
                self.contract(function),
                self.import(
                    &function
                        .summary()
                        .library()
                        .cite(function.seen.item().path(), "rows"),
                    &[],
                ),
                self.generics_of(&called),
                self.boxes_lemma(function),
                may_free,
                self.may_roam(function),
                x.nested(&found, x.unit()),
                x.pair(x.pair(x.refl(), x.refl()), x.refl()),
            ],
        ))
    }
}
