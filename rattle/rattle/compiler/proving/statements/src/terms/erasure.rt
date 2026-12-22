// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Associated types that take lifetimes, and the paths that erase those lifetimes.

use crate::names::{list, logic, quote_index};
use crate::scope::{Arguments, Form, Region, Shape, Slot, Value};
use crate::terms::{Taken, Terms};
use crate::writing::{After, Draft, concrete, draft, erasure, source};
use crate::{Error, Feature};
use antt::Term;
use types::{Access, FunctionRef, Head};

impl<'a> Terms<'a> {
    pub(crate) fn draft_erasure(&mut self, value: &Value<'a>) -> Draft<'a> {
        self.draft_path(concrete(value))
    }

    /// From a term about MIR's types, to the same at `'static`.
    pub(crate) fn draft_path(&mut self, inner: Draft<'a>) -> Draft<'a> {
        let outer = self.surroundings();
        if let Taken::Innermost(others) = self.taken {
            let outside = others.saturating_add(self.function_types);
            self.taken = Taken::Innermost(outside.saturating_add(1));
        }
        self.function_types = 0;
        self.is_erasing = true;
        inner.then(After::Restore(outer)).lambda("i")
    }

    /// Like `erasure`, for the list of all that aren't markers.
    pub fn erasure_of_all(&mut self, all: &Arguments<'a>) -> Result<Term, Error> {
        self.is_erasing = true;
        let concrete = self.generic_args(all);
        self.is_erasing = false;
        Ok(Term::lambda("i", concrete?))
    }

    /// The same for a function's parameters, and for its result. A receiver in place counts as any reference.
    pub fn erasure_of_signature(
        &mut self,
        function: FunctionRef<'a>,
        at: &Arguments<'a>,
    ) -> Result<(Term, Term), Error> {
        let ((result, parameters), mut passed) = (
            self.split_signature(function, at)?,
            Arguments::none(),
        );
        for parameter in parameters {
            passed.values.push(match parameter.shape() {
                Shape::Built(Head::Reference(Access::Owning | Access::OwningPinned)) => self
                    .scope
                    .add_node(
                        Form::Reference(Access::Shared, parameter),
                        Arguments {
                            values: Vec::new(),
                            regions: vec![Region::Static],
                            levels: Vec::new(),
                        },
                        &[],
                    ),
                _ => parameter,
            });
        }
        Ok((self.erasure_of_all(&passed)?, self.erasure(&result)?))
    }

    /// A witness's trait's arguments, with `'static` for each lifetime that its bound binds.
    pub fn bound_at_static(&mut self, witness: &Value<'a>) -> Result<Vec<Value<'a>>, Error> {
        let mut values = Vec::new();
        for value in &self.scope.bound_of(witness)?.1.values {
            let forever = vec![Region::Static; self.bound_outside(value, 0) as usize];
            values.push(self.scope.without_binder(value, &forever));
        }
        Ok(values)
    }

    /// The logic's `ByLifetimes`, for a type that mentions the arguments.
    pub(crate) fn draft_by_lifetimes(&mut self, ty: &Value<'a>) -> Result<Draft<'a>, Error> {
        if self.bound_outside(ty, 0) > 0 {
            return Err(Error::Unsupported(Feature::FamilyBinding));
        }

        let outer = self.surroundings();
        self.taken = Taken::Innermost(0);
        self.function_types = 0;
        self.is_erasing = false;
        Ok(
            draft(logic("by_lifetimes"))
                .apply(source(ty).lambda("κ"))
                .apply(erasure(ty).lambda("κ"))
                .then(After::Restore(outer)),
        )
    }

    /// The `SourceType` of a slot at these lifetimes.
    pub(crate) fn source_at(&self, slot: &Slot, regions: &[Region]) -> Result<Term, Error> {
        let mut each = Vec::new();
        for region in regions {
            each.push(self.lifetime(*region)?);
        }

        let lifetimes = list(each);
        if self.is_erasing {
            let path = logic("erasing").apply(self.variable(slot)).apply(lifetimes);
            return Ok(path.apply(Term::Innermost(self.function_types as usize)));
        }
        Ok(
            logic("at_lifetimes")
                .apply(self.variable(slot))
                .apply(lifetimes),
        )
    }

    pub(super) fn argument_lifetime(&self, index: u32) -> Term {
        let regions = match self.taken {
            Taken::Nowhere => return logic("nil"),
            Taken::Local(level) => Term::Local(level),
            Taken::Innermost(others) => Term::Innermost(
                self.function_types.saturating_add(others) as usize,
            ),
        };
        regions.apply(quote_index(index))
    }
}
