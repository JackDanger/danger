// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finding a type parameter inside a type by its declared fields alone, and a loan by its drop.

ghost { from Rattle.elaborate.specs.Internal.Typing use Extends, HasTy };
ghost { from Rattle.types.specs.Fits use HasVariants };
ghost { from Rattle.types.specs.Ranges use HasAll };
ghost { from RattleLemmas.Quantifiers use All };

use super::Context;
use super::witnesses::ignores_its_parts;
use crate::context::fields::is_just_its_fields;
use base::ItemId;
use base::checked::to_u32;
use std::collections::HashSet;
use types::{Access, Definition, DropUse, Head, Item, ItemKind, LangItem, Table, Ty};
use walk::{Preorder, Seen};

/// A struct or an enum, and one of its parameters.
type Slot = (ItemId, u32);

impl Context<'_> {
    /// Whether a field at some depth is a type parameter that isn't `Copy`. Then the type isn't
    /// trivial, and the solver needn't be asked about each type on the way.
    pub(super) fn holds_a_parameter(&mut self, ty: Ty) -> bool
        requires known { HasTy self.old.types ty }
        ensures typed { Extends self.old.types self.new.types }
    {
        let Head::Named(id) = self.types.head(ty) else {
            return false;
        };
        // A bound like `W<T>: Copy` makes a type trivial, whatever it holds.
        if matches!(self.types.lang(LangItem::Copy), Some(copy) if self.types.assumes_of_compound(copy))
        {
            return false;
        }
        let arguments = self.children(ty);
        for index in 0..arguments.len() {
            let argument = arguments.as_slice()[index];
            if matches!(self.types.head(argument), Head::Parameter(_))
                && !self.always_has(LangItem::Copy, argument)
                && self.holds((id, to_u32(index)))
            {
                return true;
            }
        }
        false
    }

    /// Whether dropping a value may need what it borrows. Inference may have copied a `'static` from another
    /// value, so that counts as any lifetime does.
    pub(crate) fn drop_may_use_a_loan(&self, ty: Ty) -> bool
        requires known { HasTy self.now.types ty }
    {
        let (mut walk, mut seen) = (Preorder::new((ty, DropUse::Drops)), HashSet::new());
        while let Some((part, how)) = walk.next() {
            let found = self.types.resolve(part);
            if !seen.insert((found, how == DropUse::Uses)) {
                continue;
            }
            if self.uses_own_loan(found, how, &mut walk) {
                return true;
            }
        }
        false
    }

    /// Otherwise this adds the parts that may.
    fn uses_own_loan(&self, found: Ty, how: DropUse, walk: &mut Preorder<(Ty, DropUse)>) -> bool
        requires known {
            HasTy self.now.types found × All (λ it. HasTy self.now.types it.0) walk.old
        }
        ensures { All (λ it. HasTy self.now.types it.0) walk.new }
    {
        let (lifetimes, children) = (
            self.types.lifetimes_at(found),
            self.types.children_at(found),
        );
        let only_drops = how == DropUse::Drops;
        match self.types.head(found) {
            Head::Closure(_) | Head::AsyncBlock(_) => return true,
            Head::Named(id) if only_drops => {
                let uses = self.types.definition(id).drop_uses();
                // Nothing fixes how many lifetimes an entry of inference has.
                if uses.len().checked_sub(lifetimes.len()) != Some(children.len()) {
                    return true;
                }
                let (own, of_children) = uses.split_at(lifetimes.len());
                for index in 0..children.len() {
                    if of_children[index] != DropUse::Ignores {
                        walk.push((children[index], of_children[index]));
                    }
                }
                return own.iter().any(|it| *it != DropUse::Ignores);
            }
            Head::Reference(Access::Shared | Access::Unique) | Head::Pointer { .. } if only_drops =>
                {
                    return false;
                }
            Head::Array | Head::Tuple => walk.enter_with(children, how),
            _ => walk.enter_with(children, DropUse::Uses),
        }
        !lifetimes.is_empty()
    }

    fn holds(&self, first: Slot) -> bool {
        let (mut seen, mut pending) = (HashSet::new(), vec![first]);
        while let Some(slot) = pending.pop() {
            if seen.insert(slot)
                && let Some(item) = self.types.find(slot.0)
                && let ItemKind::Type(definition) = item.kind()
                && may_hold(item, definition, slot.1)
                && has_as_field(item, slot.1, &mut pending)
            {
                return true;
            }
        }
        false
    }
}

/// It also adds the types of its fields that the parameter is passed to.
fn has_as_field(item: &Item, parameter: u32, pending: &mut Vec<Slot>) -> bool {
    let (table, mut seen) = (item.table(), Seen::new());
    let mut types = fields_of(item);
    while let Some(ty) = types.pop() {
        let parts = table.children_at(ty);
        match table.head_at(ty) {
            Head::Parameter(index) if index == parameter => return true,
            Head::Tuple if seen.is_new(ty) => types.extend_from_slice(parts),
            // Its other part is its length.
            Head::Array if let &[element, ..] = parts => types.push(element),
            Head::Named(inner) => add_slots(table, inner, parts, parameter, pending),
            _ => {}
        }
    }
    false
}

fn add_slots(table: &Table, id: ItemId, parts: &[Ty], parameter: u32, pending: &mut Vec<Slot>)
    requires { HasAll table.now parts.now }
{
    for index in 0..parts.len() {
        if table.head_at(parts[index]) == Head::Parameter(parameter) {
            pending.push((id, to_u32(index)));
        }
    }
}

fn fields_of(item: &Item) -> Vec<Ty>
    ensures { HasAll item.now.table result }
{
    let (ItemKind::Type(definition), _table) = (item.kind(), item.own_table()) else {
        return Vec::new();
    };
    field_types(definition)
}

fn field_types(definition: &Definition) -> Vec<Ty>
    ensures { (table : _) → HasVariants table definition.now.variants → HasAll table result }
{
    let mut types = Vec::new();
    for variant in definition.variants() {
        for field in variant.fields() {
            types.push(field.ty());
        }
    }
    types
}

/// Whether dropping it drops its fields and nothing else, and that may reach the parameter.
fn may_hold(item: &Item, definition: &Definition, parameter: u32) -> bool {
    let slot = item.generics().lifetimes().len() + parameter as usize;
    is_just_its_fields(definition)
        && item.lang() != Some(LangItem::ManuallyDrop)
        && !ignores_its_parts(Head::Named(item.id()), item.lang())
        && matches!(definition.drop_uses().get(slot), Some(it) if *it != DropUse::Ignores)
}
