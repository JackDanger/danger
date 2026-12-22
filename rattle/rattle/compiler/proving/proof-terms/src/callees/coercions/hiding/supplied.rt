// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The methods that leave the user no goal.

use super::{Met, binder_name};
use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::bounds::Called;
use crate::callees::coercions::object_limits::has_isize;
use crate::callees::objects::Listed;
use crate::items::Callable;
use crate::terms::expr::Expr;
use crate::terms::instances::Type;
use base::ItemPath;

impl<'a> Builder<'a> {
    /// For a method whose clauses say nothing here.
    pub(super) fn keeps_nothing(&self, method: Callable<'a>) -> Expr<'a> {
        let x = self.exprs;
        if method.declared.is_supplied() {
            return self.follows_plainly(method);
        }
        let required = self.at_level(method, "requires", x.unit());
        let ensured = self.at_level(method, "ensures", x.unit());
        self.follows(required, x.constantly(ensured))
    }

    /// What `Clone`'s supplied methods ensure is then only which slots are full, and both sides see that alike.
    pub(super) fn shown_by_shape(
        &self,
        met: &Met<'a>,
        listed: &Listed<'a>,
        stand_in: &Type<'a>,
    ) -> Result<Option<Expr<'a>>, Unsupported> {
        if !listed.method.declared.is_supplied()
            || listed.of.item().lang() != Some(types::LangItem::Clone)
            || self.limits_method(listed)
        {
            return Ok(None);
        }

        let x = self.exprs;
        let target = if has_isize(&met.subject) {
            Some(x.the("any-target"))
        } else {
            None
        };
        let lemmas = ItemPath::root("Rattle")
            .child(listed.of.item().krate())
            .child("specs")
            .child("Lemmas")
            .child("Traits")
            .child("Hidden");
        Ok(Some(x.apply(
            x.global(&lemmas, listed.method.item().name()),
            &[
                self.goal_decoder(&met.subject, target)?,
                self.decoder_seeing(stand_in, Some(met.is_seen), None)?,
                x.field(x.the("outer-call"), "ends"),
                x.the(&binder_name(1)),
                x.the(&binder_name(2)),
            ],
        )))
    }

    /// The lemma takes the result, and what the hidden type's method ensures of it.
    pub(super) fn as_claimed(
        &self,
        listed: &Listed<'a>,
        called: &Called<'a>,
        lemma: Expr<'a>,
    ) -> Expr<'a> {
        let x = self.exprs;
        let ensured = if self.is_raised(called.function, "ensures") {
            x.field(x.the("ensured"), "lower")
        } else {
            x.the("ensured")
        };
        let follows = x.apply(lemma, &[x.the("returned"), ensured]);
        let raised = self.at_level(listed.method, "ensures", follows);
        let both = x.value(&[
            (
                "requires",
                self.at_level(called.function, "requires", x.unit()),
            ),
            ("ensures", x.function(&["returned", "ensured"], raised)),
        ]);
        x.function(&["assumed"], both)
    }
}
