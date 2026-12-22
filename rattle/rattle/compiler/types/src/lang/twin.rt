// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The traits through which a pointer to a `dyn` implements some of the library's.
//!
//! A `dyn` has no values, so it can't implement `Debug`. It can implement `DynDebug`, which is beside
//! `Debug` and is called its twin. A twin has its trait's methods, but they take a pointer to a `dyn`.

use crate::{Head, Implementation, Item, ItemKind, Items, Owner, Parameter, Receiver};
use base::ItemId;

const PREFIX: &str = "Dyn";

/// Whether a trait with this name is a twin.
pub fn is_twin(krate: &str, name: &str) -> bool {
    may_have_twins(krate) && name.starts_with(PREFIX)
}

fn may_have_twins(krate: &str) -> bool {
    krate == "core" || krate == "alloc" || krate == "std"
}

impl Items {
    pub fn twin_of(&self, trait_id: ItemId) -> Option<ItemId> {
        let item = self.find(trait_id)?;
        if !may_have_twins(item.krate()) {
            return None;
        }
        let name = format!("{PREFIX}{}", item.name());
        Some(self.find_child(module_of(item)?, name.as_str())?.id())
    }

    /// If this is a method of a twin's derived impl, the `dyn`'s method that it calls.
    pub fn forwarded_method(&self, id: ItemId) -> Option<ItemId> {
        let function = self.find(id)?;
        if let ItemKind::Function(signature) = function.kind()
            && *signature.implementation() == Implementation::Derived
            && let Owner::Impl(owner) = signature.owner()
        {
            let trait_id = self.trait_of_twin(self.find(owner)?, self.implemented_by(owner)?)?;
            return Some(self.find_child(trait_id, function.name())?.id());
        }
        None
    }

    /// Whether this is a twin's derived impl, or one of its methods.
    pub fn is_derived_twin(&self, id: ItemId) -> bool {
        let Some(item) = self.find(id) else {
            return false;
        };
        match item.kind() {
            ItemKind::Impl(it) => {
                it.origin() == crate::Origin::Derived && item.self_head() == Some(Head::Dyn)
            }
            _ => self.forwarded_method(id).is_some(),
        }
    }

    /// Whether this is the library's impl for a pointer, whose `dyn` may have overridden the default.
    pub fn skips_dyn(&self, owner: &Item, trait_id: ItemId, default: ItemId) -> bool {
        let Some(twin) = self.twin_of(trait_id) else {
            return false;
        };
        has_bound(owner, twin) && self.find(default).is_some_and(|it| borrows_self(it))
    }

    /// Among those of the `dyn` that an impl is for.
    fn trait_of_twin(&self, owner: &Item, twin: ItemId) -> Option<ItemId> {
        let ItemKind::Impl(it) = owner.kind() else {
            return None;
        };
        let table = owner.own_table();
        for &bound in table.children_at(it.self_ty()) {
            if let Head::Bound { trait_id, .. } = table.head_at(bound)
                && self.twin_of(trait_id) == Some(twin)
            {
                return Some(trait_id);
            }
        }
        None
    }
}

fn has_bound(item: &Item, wanted: ItemId) -> bool {
    let table = item.own_table();
    for parameter in item.generics().parameters() {
        if let &Parameter::Witness(bound) = parameter
            && table.has(bound)
            && matches!(table.head_at(bound), Head::Bound { trait_id, .. } if trait_id == wanted)
        {
            return true;
        }
    }
    false
}

fn borrows_self(method: &Item) -> bool {
    matches!(method.kind(), ItemKind::Function(it) if matches!(it.receiver(), Some(Receiver::Reference(_))))
}

fn module_of(item: &Item) -> Option<ItemId> {
    let mut id = ItemId::root(item.krate());
    let mut rest = item.path().as_str().split_once("::")?.1;
    while let Some((name, later)) = rest.split_once("::") {
        id = id.child(name);
        rest = later;
    }
    Some(id)
}
