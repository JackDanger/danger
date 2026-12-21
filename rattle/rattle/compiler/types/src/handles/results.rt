// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The futures that traits' impls return. Each is a part of its impl, so whatever mentions the impl
//! depends on it.

use super::{DataRef, HeadRef, ItemRef, KindRef, OwnerRef};
use crate::{ItemKind, Origin};
use base::ItemId;
use std::collections::BTreeSet;

impl<'a> DataRef<'a> {
    /// Whether it is the future of an `async` method of a trait's impl.
    pub fn is_impl_result(self) -> bool {
        let items = self.item().items().get();
        if let Origin::Coroutine(id) = self.get().origin()
            && let Some(function) = items.find(id)
            && let ItemKind::Function(signature) = function.kind()
        {
            return items.is_in_table(signature.owner());
        }
        false
    }
}

impl<'a> ItemRef<'a> {
    /// Each such type that its header mentions, itself or through impls. A method mentions its own impl.
    pub fn impl_results(self) -> Vec<DataRef<'a>> {
        let mut roots = vec![self];
        if let KindRef::Function(function) = self.kind()
            && let OwnerRef::Impl(owner) = function.owner()
        {
            roots.push(owner.item());
        }
        ItemRef::results_from(roots)
    }

    /// Those that its header names.
    pub fn futures(self) -> Vec<DataRef<'a>> {
        let mut found = Vec::new();
        for ty in self.types() {
            if let HeadRef::Named(it) = ty.head_ref()
                && matches!(it.get().origin(), Origin::Coroutine(_))
            {
                found.push(it);
            }
        }
        found
    }

    /// Like [`Self::impl_results`], without a method's own impl.
    pub fn impl_results_in_header(self) -> Vec<DataRef<'a>> {
        ItemRef::results_from(vec![self])
    }

    fn results_from(mut pending: Vec<ItemRef<'a>>) -> Vec<DataRef<'a>> {
        let (mut found, mut seen) = (Vec::new(), BTreeSet::<ItemId>::new());
        while let Some(item) = pending.pop() {
            let mut named = item.returned_by_methods();
            for ty in item.types() {
                match ty.head_ref() {
                    HeadRef::Impl(it) => {
                        if seen.insert(it.id()) {
                            pending.push(it.item());
                        }
                    }
                    HeadRef::Named(it) if it.is_impl_result() => named.push(it),
                    _ => {}
                }
            }

            for it in named {
                if seen.insert(it.id()) {
                    found.push(it);
                }
            }
        }
        found
    }

    /// For an impl. Its trait has a family for each.
    fn returned_by_methods(self) -> Vec<DataRef<'a>> {
        let mut returned = Vec::new();
        if let KindRef::Impl(it) = self.kind()
            && matches!(it.trait_of(), Some(of) if of.get().has_family())
        {
            for method in it.methods() {
                returned.append(&mut method.item().futures());
            }
        }
        returned
    }
}
