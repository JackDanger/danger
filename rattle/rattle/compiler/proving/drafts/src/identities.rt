// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tells a generic's binder from any other of its name, so that an import's terms can find it.
//!
//! The binder is `name.identity`. No name in Rattle or in antt has a dot, so nothing that an author writes
//! can pass for one. The facade takes the identity off, and antt sees only the name.

use base::ItemId;
use types::{ItemRef, KindRef, Origin, OwnerRef};

/// For the binder of an item's type parameter's values, or of its const parameter.
pub fn as_parameter(name: &str, mut item: ItemRef<'_>, index: u32) -> String {
    // From a closure's method to its function, or a future's, and then to the trait or the impl.
    for _ in 0..4u8 {
        match around(item) {
            Some((outer, shared)) if index < shared => item = outer,
            _ => break,
        }
    }
    format!("{name}.{}-{index}", item.id().to_bits())
}

/// For the binder of an impl's `Self`.
pub fn as_self(implementation: ItemRef<'_>) -> String {
    format!("Self.{}", implementation.id().to_bits())
}

pub fn without_identity<'a>(binder: &'a str) -> &'a str {
    match binder.split_once('.') {
        Some((name, _)) => name,
        None => binder,
    }
}

/// The item whose parameters this one starts with, and how many of them.
fn around<'a>(item: ItemRef<'a>) -> Option<(ItemRef<'a>, u32)> {
    let function = match item.kind() {
        _ if item.path().is_of_closure() => function_of_closure(item.path().as_str())?,
        KindRef::Type(it) if let Origin::Coroutine(id) = it.get().origin() => id,
        KindRef::Impl(it) if let Origin::Coroutine(id) = it.get().origin() => id,
        KindRef::Function(it) => {
            let owner = match it.owner() {
                OwnerRef::Trait(of, _) | OwnerRef::Final(of) => of.item(),
                OwnerRef::Impl(of) => of.item(),
                OwnerRef::Module => return None,
            };
            return Some((owner, item.generics().inherited()));
        }
        _ => return None,
    };
    let outer = item.items().find(item.items().get().in_mir(function))?;
    Some((outer, outer.generics().parameters().len() as u32))
}

fn function_of_closure(path: &str) -> Option<ItemId> {
    let (krate, below) = path.split_once("::closure-")?.0.split_once("::")?;
    let mut id = ItemId::root(krate);
    for name in below.split("::") {
        id = id.child(name);
    }
    Some(id)
}
