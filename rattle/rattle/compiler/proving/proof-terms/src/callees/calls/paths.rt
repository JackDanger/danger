// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A function's path that is used as a closure. It has that function's contract, so its methods have no goals.

use crate::builder::Builder;
use crate::callees::bounds::Called;
use crate::items::{Callable, Member};
use crate::ownership::values::Typed;
use crate::terms::expr::Expr;
use statements::Referent;

impl<'a> Builder<'a> {
    /// The function whose contract it has, if it is a method of such a closure.
    pub(crate) fn referent_of(&self, method: Callable<'a>) -> Option<Referent<'a>> {
        self.stated(statements::referent_of(self.plan.summaries(), method.item()))
            .ok()?
    }

    /// `call` calls the function, and the weaker traits' methods call `call`.
    fn calls_referent(&self) -> bool {
        self.own.item().name() == "call"
    }

    /// A proof of the closure's `pre`.
    fn own_pre(&self) -> Option<Expr<'a>> {
        self.known_proof(self.own_clause("requires", None).term)
    }

    /// In such a method, its one call's `requires`.
    pub(crate) fn required_by_path(&self, claim: Typed<'a>) -> Option<Expr<'a>> {
        if let Some(anything) = self.never_called() {
            return Some(anything);
        }

        let (x, referent) = (self.exprs, self.referent_of(self.own)?);
        let mut proof = self.own_pre()?;
        if self.calls_referent() {
            proof = x.lowered(proof);
            if referent.reads_call("requires") {
                proof = x.apply(proof, &[self.state.this_call.typed.term]);
            }
        }
        Some(claim.backward(x, x.convert(claim.term, proof, true)))
    }

    /// In such a method, its `post`, from what its one call ensured as that is written.
    pub(crate) fn ensured_by_path(&self, ensured: Expr<'a>) -> Expr<'a> {
        let x = self.exprs;
        match &self.referent_of(self.own) {
            Some(referent) if self.calls_referent() => x.lifted(if referent.reads_call("ensures") {
                x.pair(self.state.this_call.typed.term, ensured)
            } else {
                ensured
            }),
            _ => ensured,
        }
    }

    /// A proof of anything, in a method of one that nothing calls.
    pub(crate) fn never_called(&self) -> Option<Expr<'a>> {
        if !statements::is_uncalled_path(self.plan.summaries(), self.own.item()) {
            return None;
        }
        let x = self.exprs;
        Some(x.call("from_empty", &[x.lowered(self.own_pre()?)]))
    }

    /// For a call of such a method, the call of the function and its values. Both have the same guarantees.
    pub(crate) fn behind_path(
        &mut self,
        called: &Called<'a>,
        values: &[Expr<'a>],
    ) -> Option<(Called<'a>, Vec<Expr<'a>>)> {
        let (referent, tuple) = (self.referent_of(called.function)?, *values.get(1)?);
        let inner = self.call_of(&referent, called)?;

        let (count, mut fields) = (self.arity(inner.function), Vec::new());
        for index in 0..count {
            let mut field = tuple;
            for name in &statements::tuple_path(index, count) {
                field = self.exprs.field(field, name);
            }
            fields.push(field);
        }
        Some((inner, fields))
    }

    /// A closure is used only at its own levels.
    fn call_of(&mut self, referent: &Referent<'a>, called: &Called<'a>) -> Option<Called<'a>> {
        let (levels, mut arguments) = (called.function.levels, Vec::new());
        for ty in &referent.arguments {
            let written = self.item_type(*ty, &called.lifetimes, levels, &called.arguments);
            arguments.push(self.normalized(&written));
        }

        if let Some((ty, index, declared)) = referent.method {
            let written = self.item_type(ty, &called.lifetimes, levels, &called.arguments);
            let witness = self.normalized(&written);
            return self.method_at(&witness, Member::new(index, declared), &arguments);
        }
        let count = referent.function.item().generics().lifetimes().len();
        Some(Called {
            function: self.callable_at(referent.function, referent.levels).ok()?,
            lifetimes: vec![self.exprs.list(&[]); count],
            arguments,
            bound: None,
        })
    }
}
