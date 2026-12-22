// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An impl's methods that only call a default body with a mark or an allowance. None is recursive,
//! since it has no source to give a size.

use super::Caller;
use crate::plan::ranking::{ranked_callees, without_terms};
use crate::{Plan, cycles};
use base::ItemId;
use types::{FunctionRef, OwnerRef};

impl<'a> Plan<'a> {
    fn unassumed_by(&self, function: ItemId) -> Vec<FunctionRef<'a>> {
        match self.callee(function) {
            Some(own) => statements::unassumed_by_inherited(self.summaries, own.function),
            None => Vec::new(),
        }
    }

    /// Such a method doesn't need its impl's later defaults, or itself.
    pub(super) fn without_unassumed(
        &self,
        function: ItemId,
        mut reached: Vec<ItemId>,
    ) -> Vec<ItemId> {
        if let Some(own) = self.callee(function)
            && let OwnerRef::Impl(owner) = &own.function.owner()
        {
            for method in self.unassumed_by(function) {
                let unused = owner.id().child(method.item().name());
                reached.retain(|id| *id != unused);
            }
        }
        reached
    }

    /// A function that such a method rests on gets only that method's partial contract.
    pub(super) fn break_inherited_cycles(&mut self, calls: &mut cycles::Edges) {
        for cycle in cycles::in_order(calls) {
            let (mut first, mut others) = (None, Vec::new());
            for id in cycle {
                if self.unassumed_by(id).is_empty() {
                    others.push(id);
                } else {
                    let key = first.unwrap_or(id);
                    first = Some(key);
                    self.inherited.insert(id, key);
                }
            }

            for id in others {
                if first.is_some()
                    && let Some(mut function) = self.functions.remove(&id)
                {
                    function.caller.below_inherited = first;
                    function.uses = without_terms(&self.uses_with_terms(&function));
                    calls.insert(id, ranked_callees(function.uses()));
                    self.functions.insert(id, function);
                }
            }
        }
    }

    pub(super) fn is_below_inherited(&self, caller: Caller, callee: ItemId) -> bool {
        matches!((caller.below_inherited, self.inherited.get(&callee)), (Some(one), Some(other)) if one == *other)
    }
}
