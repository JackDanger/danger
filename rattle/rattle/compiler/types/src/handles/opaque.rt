// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Handles on a future or a returned `impl Trait`.

ghost { from Rattle.types.specs.Internal.Opaque use IsImplOfOpaque, IsOpaque };
ghost { from Rattle.types.specs.Checks.Strict use HasCountsOf };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };

use super::{ClosedItems, DataRef, FunctionRef, FutureRef, KindRef, TraitImplRef, TypeRef};
use crate::{REAL, RETURNED, returned_impl_name};
use base::ItemId;

/// A type that only one function can make.
#[derive(Clone, Copy)]
pub struct OpaqueRef<'a> {
    pub ty: DataRef<'a>,
    future: Option<FutureRef<'a>>,
    ghost is_opaque: { IsOpaque ty.item future },
}

impl<'a> OpaqueRef<'a> {
    /// Those that have members. A future's are of `Future`, and then of `Drop`.
    pub fn impls(self) -> Vec<TraitImplRef<'a>>
        ensures { All (IsImplOfOpaque self.ty.item) result }
    {
        let mut impls = Vec::new();
        if let Some(future) = &self.future {
            impls.push(future.polls);
            if let Some(drops) = &future.drops {
                impls.push(*drops);
            }
            return impls;
        }

        let items = self.ty.item().items();
        for &id in &items.get().impls_of_returned(self.ty.id()) {
            if let Some(it) = items.find_trait_impl(id)
                && !it.bound.of.get().is_marker()
            {
                impls.push(it);
            }
        }
        impls
    }
}

impl<'a> ClosedItems<'a> {
    /// What a returned `impl Trait`, or one of its impls, stands for.
    pub fn real_of(self, hidden: ItemId) -> Option<TypeRef<'a>> {
        let alias = self.find(hidden.child(REAL))?;
        match alias.kind() {
            KindRef::Alias(real) if alias.name() == REAL => Some(real),
            _ => None,
        }
    }
}

impl<'a> FunctionRef<'a> {
    /// The real witness for each trait of the first `impl Trait` in its result. They have its generics.
    pub fn returned_witnesses(self) -> Vec<TypeRef<'a>> {
        let (items, ty, mut all) = (self.item().items(), self.id().child(RETURNED), Vec::new());
        while let Some(real) = items.real_of(ty.child(&returned_impl_name(all.len()))) {
            all.push(real);
        }
        all
    }

    /// Whether the real type of an `impl Trait` in its result has one.
    pub fn gives_a_future(self) -> bool {
        let item = self.item();
        item.items().real_of(self.id().child(RETURNED)).is_some() && !item.futures().is_empty()
    }

    /// Its future.
    pub fn opaque(self) -> Option<OpaqueRef<'a>>
        ensures { IfSome result λ it. HasCountsOf self.item.item.now it.ty.item.item.now }
    {
        let future = self.future()?;
        Some(OpaqueRef {
            ty: future.ty,
            future: Some(future),
        })
    }
}
