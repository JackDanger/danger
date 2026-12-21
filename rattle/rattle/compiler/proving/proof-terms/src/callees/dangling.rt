// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Refuses the uses of what a function marks `#[may_dangle]`.

use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::bounds::Called;
use crate::handles::Place;
use crate::items::Callable;
use crate::terms::expr::{Expr, count};
use crate::terms::instances::Type;
use crate::walks::Preorder;
use statements::Form;
use types::{Head, LangItem, OwnerRef};

impl<'a> Builder<'a> {
    /// Only a drop has a lifetime parameter that may have ended.
    pub(crate) fn check_not_dangling(&self, region: Expr<'a>) -> Result<(), Unsupported> {
        for (_, key) in &self.dangling_parameters() {
            if self.keys_in(region).contains(key) {
                return self.unsupported(
                    "a drop that uses a lifetime which it marks `#[may_dangle]`",
                );
            }
        }
        Ok(())
    }

    pub(crate) fn check_pointer_lasts(&mut self, pointer: Place<'a>) -> Result<(), Unsupported> {
        if self.dangling_parameters().is_empty() {
            return Ok(());
        }

        let ty = self.type_of(pointer);
        match ty.lifetimes.first() {
            Some(region) => self.check_not_dangling(*region),
            None => Ok(()),
        }
    }

    /// A callee assumes that each of its lifetimes lasts the call, unless it is such a drop too.
    pub(crate) fn check_lifetimes_last(&self, called: &Called<'a>) -> Result<(), Unsupported> {
        if self.dangling_parameters().is_empty() {
            return Ok(());
        }

        let exempt = called.function.item().dangling_lifetimes();
        for (index, lifetime) in called.lifetimes.iter().enumerate() {
            if !exempt.contains(&count(index)) {
                self.check_not_dangling(self.region_in_call(*lifetime))?;
            }
        }

        let of = statements::trait_of_method(called.function.declared);
        if !matches!(of, Some(it) if it.item().lang() == Some(LangItem::Drop)) {
            for argument in &called.arguments {
                for lifetime in &self.lifetimes_in(argument) {
                    self.check_not_dangling(self.region_in_call(*lifetime))?;
                }
            }
        }
        Ok(())
    }

    /// A call through a function pointer or a `dyn` of this type needs all of its regions.
    pub(crate) fn check_code_lasts(
        &self,
        code: &Type<'a>,
        regions: &[Expr<'a>],
    ) -> Result<(), Unsupported> {
        for region in regions {
            self.check_not_dangling(*region)?;
        }
        self.check_unmarked(code)
    }

    /// The logic asks no token for the types of such a call, but code that has no proof may still read them.
    pub(crate) fn check_unmarked(&self, code: &Type<'a>) -> Result<(), Unsupported> {
        let (marked, mut walk) = (self.marked_parameters()?, Preorder::of(code));
        while let Some(it) = walk.next() {
            if matches!(it.head, Head::Parameter(index) if marked.contains(&index)) {
                return self.unsupported(
                    "a call through a pointer or a `dyn` that mentions a type which is marked `#[may_dangle]`",
                );
            }
            walk.enter(&it.parts);
        }
        Ok(())
    }

    /// Says why a method has no contract, if a `drop` leaves out a bound by its trait.
    pub(crate) fn check_not_idle(&self, callee: Callable<'a>) -> Result<(), Unsupported> {
        let OwnerRef::Trait(of, _) = callee.declared.owner() else {
            return Ok(());
        };

        let mut terms = self.scope_of(self.own)?;
        for (_, witness) in &self.stated(statements::idle_bounds(&mut terms))? {
            if matches!(witness.form(), Form::Assumed(idle) if idle.id() == of.id()) {
                return self.unsupported("a drop that uses a bound which mentions what may dangle");
            }
        }
        Ok(())
    }

    /// The marked types of the function, or of the one that a closure or an `async` block is in. A `drop` adds
    /// the bounds that mention one, for their associated types.
    fn marked_parameters(&self) -> Result<Vec<u32>, Unsupported> {
        let own = self.written_function().item();
        let function = match self.stated(statements::enclosing_function(own))? {
            Some(outer) => outer.item(),
            None => own,
        };

        let mut marked = self.plan.summaries().dangling(function.id());
        if function.is_of_written_drop() {
            marked.append(&mut function.dangling_parameters());
        }
        Ok(marked)
    }
}
