// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A marker's condition on an associated type, as in `A::Item: Send`, at a field's arguments.

ghost { from Rattle.resolve.specs.Arities use IsChecked };
ghost { from Rattle.resolve.specs.Rounds use IsOf };
ghost { from Rattle.resolve.specs.Terms use HasFirsts };
ghost { from Rattle.types.specs.Closure.Closed use HasItsTraits, HasTraits };
ghost { from Rattle.types.specs.Ranges use HasAll };
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Options use IfSome };

use super::Walk;
use crate::Definitions;
use crate::inferred::arity::check_arities;
use crate::inferred::{Condition, Need};
use base::ItemId;
use types::{Head, Item, ItemKind, Parameter, Table, Ty};
use walk::Preorder;

/// What is needed of the witness that is the type's argument at this position.
#[derive(Clone, Copy)]
pub(super) struct Projected {
    pub(super) position: usize,
    pub(super) need: Need,
}

/// For a condition in the type's own table, which starts with its parameters.
pub(super) fn on_own_witness(item: &Item, ty: Ty, needed: ItemId) -> Option<Projected> {
    let (witness, need) = on_witness(item.own_table(), ty, needed)?;
    Some(Projected {
        position: witness.index() as usize,
        need,
    })
}

/// For a bound of an impl whose type has these arguments.
pub(super) fn push_projected(
    table: &Table,
    arguments: &[Ty],
    subject: Ty,
    needed: ItemId,
    all: &mut Vec<Projected>,
) -> Option<()> {
    let (witness, need) = on_witness(table, subject, needed)?;
    let position = arguments.iter().position(|argument| *argument == witness)?;
    all.push(Projected { position, need });
    Some(())
}

impl<'a> Walk<'a> {
    /// If the witness gives the associated type a value, requires the trait of that value instead, and
    /// says so. A value may hold the type that it is the value of, so each is followed once.
    pub(super) fn follow(
        &self,
        witness: Ty,
        need: Need,
        followed: &mut Vec<Condition>,
        required: &mut Preorder<Condition>,
    ) -> bool
        requires known { IsOf self.now.definitions.now.items self.now.known.now }
        requires has { Has self.now.item.now.table witness }
        requires required { HasFirsts self.now.item.now.table required.old }
        requires traits { HasTraits self.now.definitions.now.items }
        ensures { HasFirsts self.now.item.now.table required.new }
    {
        let Some(part) = need.part else {
            return false;
        };
        if followed.contains(&(witness, need)) {
            return true;
        }

        let is_known = self
            .require_value(witness, part, need.trait_id, required)
            .is_some();
        if is_known {
            followed.push((witness, need));
        }
        is_known
    }

    fn require_value(
        &self,
        witness: Ty,
        part: u32,
        trait_id: ItemId,
        required: &mut Preorder<Condition>,
    ) -> Option<()>
        requires known { IsOf self.now.definitions.now.items self.now.known.now }
        requires has { Has self.now.item.now.table witness }
        requires required { HasFirsts self.now.item.now.table required.old }
        requires traits { HasTraits self.now.definitions.now.items }
        ensures { HasFirsts self.now.item.now.table required.new }
    {
        let table = self.item.own_table();
        let Head::Impl(id) = table.head_at(witness) else {
            let value = value_in(table, bound_of(self.item, witness)?, part)?;
            required.push((value, Need::to_implement(trait_id)));
            return Some(());
        };

        // The value is in the impl's table, so it is like the field of a type with the impl's parameters.
        let item = checked_item(self.definitions, id)?;
        let value = value_in(item.own_table(), implemented_by(item)?, part)?;
        let inside = Walk { item, ..*self };
        let conditions = inside.conditions_of(value, trait_id)?;
        self.require_conditions(item, table.children_at(witness), &conditions, required)
            .then_some(())
    }

    /// It follows no further value, so it gives `None` if the type needs another impl's.
    fn conditions_of(&self, whole: Ty, trait_id: ItemId) -> Option<Vec<Condition>>
        requires item { IsChecked self.now.definitions.now.items self.now.item.now }
        requires known { IsOf self.now.definitions.now.items self.now.known.now }
        requires has { Has self.now.item.now.table whole }
        requires traits { HasTraits self.now.definitions.now.items }
        ensures { IfSome result (λ it. HasFirsts self.now.item.now.table it) }
    {
        let mut required = Preorder::new((whole, Need::to_implement(trait_id)));
        let mut conditions = Vec::new();
        while let Some((ty, need)) = required.next() {
            if !self.require(ty, need, &mut required, &mut conditions) {
                return None;
            }
        }
        Some(conditions)
    }
}

fn checked_item(definitions: &Definitions, id: ItemId) -> Option<&Item>
    requires { HasTraits definitions.now.items }
    ensures {
        IfSome result λ it.
          IsChecked definitions.now.items it.now × HasItsTraits definitions.now.items it.now
    }
{
    let item = definitions.items().find_known(id)?;
    if !definitions.items().knows_types(item) {
        return None;
    }
    match check_arities(definitions, item) {
        Ok(()) => Some(item),
        Err(_) => None,
    }
}

fn implemented_by(item: &Item) -> Option<Ty> {
    match item.kind() {
        ItemKind::Impl(it) => it.implements(),
        _ => None,
    }
}

/// If the witness is one of the item's parameters, with which its table starts.
fn bound_of(item: &Item, witness: Ty) -> Option<Ty> {
    match item.generics().parameters().get(witness.index() as usize)? {
        &Parameter::Witness(bound) => Some(bound),
        _ => None,
    }
}

/// Whether a witness's bound has a `for<..>`. A derived impl can't name its associated types.
pub(super) fn is_for_all(item: &Item, witness: Ty) -> bool {
    let (table, Some(bound)) = (item.own_table(), bound_of(item, witness)) else {
        return false;
    };
    table.has(bound) && matches!(table.head_at(bound), Head::Bound { binds, .. } if binds > 0)
}

/// What a bound binds an associated type to.
fn value_in(table: &Table, bound: Ty, part: u32) -> Option<Ty>
    ensures { IfSome result (Has table.now) }
{
    let mut position = 0usize;
    loop {
        let child = child_in(table, bound, position)?;
        if table.head_at(child) == Head::Binding(part) {
            return child_in(table, child, 0);
        }
        position = position.checked_add(1)?;
    }
}

/// If the type is a plain associated type, its witness and what is needed of that.
fn on_witness(table: &Table, ty: Ty, trait_id: ItemId) -> Option<Condition> {
    if !table.has(ty) || !table.lifetimes_at(ty).is_empty() {
        return None;
    }
    let Head::Part(index) = table.head_at(ty) else {
        return None;
    };
    let part = Some(index);
    Some((child_in(table, ty, 0)?, Need { trait_id, part }))
}

fn child_in(table: &Table, whole: Ty, index: usize) -> Option<Ty>
    ensures { IfSome result (Has table.now) }
{
    if !table.has(whole) {
        return None;
    }
    let children = table.children_at(whole);
    if index < children.len() {
        Some(children[index])
    } else {
        None
    }
}
