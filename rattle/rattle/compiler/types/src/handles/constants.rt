// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A trait's constants, as contracts see them. Each is a member that every impl gives.

use super::{ImplRef, ItemRef, KindRef, TraitRef, TypeRef};
use crate::{GhostMembers, Head, Initializer, Owner, Ty};
use base::checked::to_u32;

#[derive(Clone, Copy)]
pub struct ConstantRef<'a> {
    pub item: ItemRef<'a>,
    /// Among its trait's constants.
    pub index: u32,
    pub ty: TypeRef<'a>,
}

/// Where an impl's table finds a constant.
#[derive(Clone, Copy)]
pub enum ConstantIn<'a> {
    /// In the static of this item, which is the impl's own or the trait's default.
    Static(ItemRef<'a>),
    /// In one of the impl's const parameters.
    Parameter(TypeRef<'a>),
    /// In the table of one of the impl's witness parameters.
    Table(TypeRef<'a>, ConstantRef<'a>),
}

impl<'a> ItemRef<'a> {
    pub fn constant_type(self) -> Option<TypeRef<'a>> {
        Some(self.ty(self.get().constant_ty()?))
    }

    /// It is `None` unless this is a trait's constant that contracts state.
    pub fn as_trait_constant(self) -> Option<ConstantRef<'a>> {
        let (Owner::Trait(id, _), _) = self.get().constant()? else {
            return None;
        };
        let KindRef::Trait(of) = self.items().find(id)?.kind() else {
            return None;
        };
        for it in of.constants() {
            if it.item.id() == self.id() {
                return Some(it);
            }
        }
        None
    }

    fn parameter_at(self, index: u32) -> Option<TypeRef<'a>> {
        let ty = Ty::from_index(index);
        if self.get().table().has(ty) {
            Some(self.ty(ty))
        } else {
            None
        }
    }
}

impl<'a> TraitRef<'a> {
    /// Those that contracts state, in order.
    pub fn constants(self) -> Vec<ConstantRef<'a>> {
        let (ids, mut stated) = (self.get().constants(), Vec::new());
        for position in 0..ids.len() {
            if let Some(item) = self.item().items().find(ids[position])
                && let Some(ty) = item.constant_type()
                && is_stated(ty)
            {
                let index = to_u32(position);
                stated.push(ConstantRef { item, index, ty });
            }
        }
        stated
    }

    /// Its ghost members, counting its constants.
    pub fn ghosts(self) -> GhostMembers {
        if self.constants().is_empty() {
            self.get().ghosts()
        } else {
            GhostMembers::SomeLackDefaults
        }
    }
}

impl<'a> ImplRef<'a> {
    pub fn constant(self, declared: ConstantRef<'a>) -> Option<ConstantIn<'a>> {
        let (items, name) = (self.item().items(), declared.item.name());
        let own = match items.find(self.id().child(name)) {
            Some(it) if it.name() == name => it,
            _ => return Some(ConstantIn::Static(declared.item)),
        };
        Some(match own.get().constant()?.1 {
            Initializer::Parameter(index) => ConstantIn::Parameter(own.parameter_at(index)?),
            Initializer::Forwarded(other, index) => ConstantIn::Table(
                own.parameter_at(index)?,
                items.find(other)?.as_trait_constant()?,
            ),
            _ => ConstantIn::Static(own),
        })
    }
}

/// TODO(constants): state a type that has code or an associated type in it.
fn is_stated(ty: TypeRef<'_>) -> bool {
    let mut pending = vec![ty];
    while let Some(part) = pending.pop() {
        if matches!(
            part.head(),
            Head::Function { .. } | Head::Dyn | Head::Part(_) | Head::Apply(_)
        ) {
            return false;
        }
        for child in part.children() {
            pending.push(child);
        }
    }
    true
}
