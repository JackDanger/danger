// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the headers of a proof's callees say, so that each is worked out once.

use crate::Unsupported;
use crate::builder::Builder;
use crate::items::Callable;
use crate::terms::rows::{Key, Rows, mix};
use statements::{Constraint, Terms, all_constraints};
use std::sync::Arc;
use types::{FunctionRef, TraitRef};

#[derive(Clone, Drop)]
struct Known<'a, T> {
    function: FunctionRef<'a>,
    value: T,
}

impl<'a, T> Key<Known<'a, T>> for FunctionRef<'a> {
    fn hash(&self) -> u64 {
        mix(0, self.id().to_bits())
    }

    fn is_of(&self, row: &Known<'a, T>) -> bool {
        self.item().get().is_same(row.function.item().get())
    }
}

pub(crate) type Constraints<'a> = Arc<Vec<Constraint<'a>>>;

#[derive(Drop)]
pub(crate) struct Scopes<'a> {
    plain: Rows<Known<'a, Arc<Terms<'a>>>>,
    /// As they are once these constraints have been listed.
    constrained: Rows<Known<'a, (Arc<Terms<'a>>, Constraints<'a>)>>,
    own_constraints: Rows<Known<'a, Vec<bool>>>,
}

impl<'a> Scopes<'a> {
    pub(crate) fn new() -> Self {
        Scopes {
            plain: Rows::new(),
            constrained: Rows::new(),
            own_constraints: Rows::new(),
        }
    }
}

impl<'a> Builder<'a> {
    pub(crate) fn scope_of(&self, callee: Callable<'a>) -> Result<Terms<'a>, Unsupported> {
        let (function, summaries) = (callee.declared, self.plan.summaries());
        if let Some(known) = self.scopes.plain.find(&function) {
            return Ok(Terms::clone(&known.value));
        }

        let mut terms = self.stated(Terms::new(callee.item()))?;
        terms.unassumed = statements::unassumed_in(summaries, function);
        terms.leave_out_unused(summaries);
        terms.outliving = summaries.outliving(callee.id());
        let value = Arc::new(terms.clone());
        self.scopes.plain.add(&function, Known { function, value });
        Ok(terms)
    }

    /// With its constraints, in the order of its contract.
    pub(crate) fn constrained_scope_of(
        &self,
        callee: Callable<'a>,
    ) -> Result<(Terms<'a>, Constraints<'a>), Unsupported> {
        let function = callee.declared;
        if let Some(known) = self.scopes.constrained.find(&function) {
            return Ok((Terms::clone(&known.value.0), known.value.1.clone()));
        }

        let mut terms = self.scope_of(callee)?;
        let all = Arc::new(self.stated(all_constraints(&mut terms, self.plan.summaries()))?);
        let value = (Arc::new(terms.clone()), all.clone());
        self.scopes
            .constrained
            .add(&function, Known { function, value });
        Ok((terms, all))
    }

    /// For each constraint of a trait's method, whether it doesn't get that from its trait.
    pub(crate) fn own_constraints_of(
        &self,
        function: FunctionRef<'a>,
        owner: TraitRef<'a>,
    ) -> Option<Vec<bool>> {
        if let Some(known) = self.scopes.own_constraints.find(&function) {
            return Some(known.value.clone());
        }

        let summaries = self.plan.summaries();
        let found = self.tried(statements::own_constraints(summaries, function, owner))?;
        let value = found.clone();
        let table = &self.scopes.own_constraints;
        table.add(&function, Known { function, value });
        Some(found)
    }
}
