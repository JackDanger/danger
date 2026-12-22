// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Assuming the bounds of the type that a `dyn` hides.

ghost {
  from Rattle.traits.specs.Assumptions use AssumeTraits, AssumesTrait, HasAnyAssumption, HasAssumed
};
ghost { from Rattle.traits.specs.Solving use IsReady };
ghost { from Rattle.types.specs.Closure.Closed use IsClosed, Knows };
ghost { from Rattle.types.specs.Known use Keeps };
ghost { from Rattle.types.specs.Table use Has };

use super::Solver;
use crate::assumed::{Assumed, add_supertraits};
use crate::bounds::{fixed_values, trait_in};
use crate::unclosed::has_types;
use base::{SmallVec, checked};
use types::proved::Inference;
use types::{Head, Items, Part, Ty};

impl<'a> Solver<'a> {
    /// A solver for which the parameter `hidden` meets each of a `dyn`'s bounds. Their witnesses are the
    /// parameters after it.
    pub(crate) fn opening(&self, inference: &mut Inference, object: Ty, hidden: u32) -> Self
        requires ready { IsReady self.now inference.old }
        requires has { Has inference.old.table object }
        ensures keeps { Keeps self.now.items.now inference.old inference.new }
        ensures items { result.items.now ≡ self.now.items.now }
        ensures ready { IsReady result inference.new }
    {
        let mut more = listed(self.items, inference, object, hidden);
        let mut goals = inference.take_goals();
        add_supertraits(self.items, inference, &mut more, &mut goals);

        let mut assumed = SmallVec::from_slice(self.assumed());
        assumed.extend_from_slice(more.as_slice());
        let mut solver = Solver::assuming(self.items, self.impls, self.item, self.nesting, assumed);
        solver.set_trust(self.trust);
        solver.prepared(inference, goals)
    }

    /// A type that is taken from an opened `dyn`'s witness names no lifetimes. So a `for<..>` bound
    /// mustn't leave one open, or it would be one type at every lifetime.
    pub fn can_open(&self, inference: &Inference, object: Ty) -> bool
        requires ready { IsReady self.now inference.now }
        requires has { Has inference.now.table object }
    {
        for &bound in inference.children(object) {
            if inference.table().taken_at(inference.resolve(bound)) > 0
                && leaves_types_open(self.items, inference, bound)
            {
                return false;
            }
        }
        true
    }
}

/// It counts each type of another trait that this one's bounds lead to.
fn leaves_types_open(items: &Items, inference: &Inference, bound: Ty) -> bool
    requires closed { IsClosed items.now }
    requires knows { Knows items.now inference.now.table }
    requires has { Has inference.now.table bound }
{
    let Some(trait_id) = trait_in(inference.head(bound)) else {
        return true;
    };
    let (table, parts) = (
        items.known(trait_id).table(),
        items.known_trait(trait_id).parts(),
    );
    for index in 1..parts.len() {
        let is_open = match &parts[index] {
            Part::Type(_) => fixed_values(inference, bound, checked::to_u32(index)).is_empty(),
            Part::Family(_) => true,
            Part::Witness(declared) => match trait_in(table.head_at(*declared)) {
                Some(other) => has_types(items, other),
                None => false,
            },
        };
        if is_open {
            return true;
        }
    }
    false
}

fn listed(items: &Items, inference: &mut Inference, object: Ty, hidden: u32) -> SmallVec<Assumed>
    requires closed { IsClosed items.now }
    requires has { Has inference.old.table object }
    requires knows { Knows items.now inference.old.table }
    ensures keeps { Keeps items.now inference.old inference.new }
    ensures has { HasAssumed inference.new.table result }
    ensures traits { AssumeTraits items.now result }
{
    let (mut parameter, mut all) = (hidden, SmallVec::new());
    let bounds = SmallVec::from_slice(inference.children(object));
    for &bound in bounds.as_slice() {
        parameter = parameter.saturating_add(1);
        if let Some(it) = at_hidden(items, inference, bound, hidden, parameter) {
            all.push(it);
        }
    }
    all
}

/// A `dyn`'s bound leaves out `Self`.
fn at_hidden(
    items: &Items,
    inference: &mut Inference,
    listed: Ty,
    hidden: u32,
    parameter: u32,
) -> Option<Assumed>
    requires closed { IsClosed items.now }
    requires has { Has inference.old.table listed }
    requires knows { Knows items.now inference.old.table }
    ensures keeps { Keeps items.now inference.old inference.new }
    ensures has { HasAnyAssumption inference.new.table result }
    ensures is_trait { AssumesTrait items.now result }
{
    let mut parts = SmallVec::new();
    parts.push(inference.leaf(Head::Parameter(hidden)));
    let (head, children) = inference.node(listed);
    parts.extend_from_slice(children);
    let lifetimes = SmallVec::from_slice(inference.lifetimes(listed));
    let bound = inference.make(head.with_self(true), lifetimes.as_slice(), parts.as_slice());
    let witness = inference.leaf(Head::Parameter(parameter));
    Assumed::new(items, inference, bound, witness)
}

/// Whether a supertrait that a `dyn` doesn't list may have `Self` in its other arguments, where the `dyn`
/// can't stand in for it. Any `dyn` there counts, since the call can always open it instead.
pub(crate) fn has_self_again(inference: &Inference, bound: Ty, witness: Ty) -> bool
    requires { Has inference.now.table bound × Has inference.now.table witness }
{
    if !matches!(inference.head(witness), Head::Part(_)) {
        return false;
    }
    let arguments = inference.children(bound);
    for index in 1..arguments.len() {
        if inference.contains(arguments[index], Head::Dyn) {
            return true;
        }
    }
    false
}
