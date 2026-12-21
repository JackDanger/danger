// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A closure has all of its function's bounds, but its contracts assume only the methods of those it uses.

use crate::callable::Constraint;
use crate::scope::lifetimes::declared_in;
use crate::scope::{Region, Slot, Sort, Value};
use crate::terms::Terms;
use crate::{Error, Summaries};
use types::{FunctionRef, KindRef, OwnerRef};

impl<'a> Terms<'a> {
    /// See `Summaries::unused_bounds`. A closure may outlive a type that it never uses, though an
    /// `async` block's future may not.
    pub fn leave_out_unused(&mut self, summaries: &Summaries) {
        if let Some(unused) = summaries.unused_by_closure(self.item.id())
            && crate::block_of(self.item.path()).is_none()
        {
            self.scope.forget_lives(unused, summaries);
        }
        self.unused_bounds = summaries.unused_bounds(self.item.id());
    }

    pub(crate) fn asks_token(&self, variable: usize) -> bool {
        self.scope.has_token(variable)
            && !self
                .scope
                .slots()
                .get(variable)
                .is_some_and(|slot| self.leaves_out(slot))
    }

    fn leaves_out(&self, slot: &Slot) -> bool {
        slot.path
            .first()
            .is_some_and(|root| self.unused_bounds.contains(root))
    }

    /// What has to last the call for a lifetime's slot. It is `'static` for one that a closure ignores.
    /// Those after the closure's own are a generic method's, which its caller picks.
    pub fn lasting_region(&self, slot: &Slot) -> Region {
        if let (Sort::Lifetime, [index]) = (slot.sort, slot.path.as_slice())
            && let KindRef::Function(method) = self.item.kind()
            && *index < self.item.generics().lifetime_count()
            && ignores(method, *index)
        {
            return Region::Static;
        }
        Region::Slot(slot.index)
    }
}

/// Calling a pointer to a `dyn` uses no bound, so that needs only the lifetimes in its signature.
fn ignores(method: FunctionRef<'_>, lifetime: u32) -> bool {
    if calls_a_dyn(method) {
        !declared_in(method.ty()).contains(&(lifetime as usize))
    } else {
        method.ignores_lifetime(lifetime)
    }
}

pub(crate) fn calls_a_dyn(method: FunctionRef<'_>) -> bool {
    matches!(method.owner(), OwnerRef::Impl(owner) if owner.item().get().is_dyn_call())
}

pub(crate) fn without_unused<'a>(
    terms: &mut Terms<'a>,
    all: Vec<Constraint<'a>>,
) -> Result<Vec<Constraint<'a>>, Error> {
    if terms.unused_bounds.is_empty() {
        return Ok(all);
    }

    let (unused, mut kept) = (unused_witnesses(terms)?, Vec::new());
    for constraint in all {
        let is_unused_type = match &constraint {
            Constraint::TypeLives(it, _) => terms.leaves_out(&it.slot),
            Constraint::LastsTheCall(slot) => terms.scope.is_forgotten(slot.index),
            _ => false,
        };
        if !is_method_of(&constraint, &unused) && !is_unused_type {
            kept.push(constraint);
        }
    }
    Ok(kept)
}

/// With the witnesses among their parts.
pub(crate) fn unused_witnesses<'a>(terms: &mut Terms<'a>) -> Result<Vec<Value<'a>>, Error> {
    let (own, mut witnesses) = (terms.scope.own(), Vec::new());
    for slot in &terms.scope.slots().to_vec() {
        if let (Sort::Witness, [root, ..]) = (slot.sort, slot.path.as_slice())
            && terms.unused_bounds.contains(root)
        {
            witnesses.push(terms.scope.follow(&slot.path, &own)?);
        }
    }
    Ok(witnesses)
}

fn is_method_of<'a>(constraint: &Constraint<'a>, witnesses: &[Value<'a>]) -> bool {
    match constraint {
        Constraint::Method(witness, ..)
        | Constraint::GenericMethod(witness, ..)
        | Constraint::FamilyMethod(witness, ..) => witnesses.iter().any(|it| it.is(witness)),
        _ => false,
    }
}
