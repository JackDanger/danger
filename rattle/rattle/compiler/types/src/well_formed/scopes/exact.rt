// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether each type has exactly the lifetimes and children that its head takes.

ghost { from Rattle.types.specs.Internal.Viewing use seen };
ghost { from Rattle.types.specs.Checks.Strict use CompletesFamily, HasExactCounts, IsExact };
ghost { from Rattle.types.specs.Table use Has };
ghost { from Rattle.types.types use table-Ty as Ty };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Tests use IsTrue };

use super::In;
use crate::well_formed::view::lifetime_count;
use crate::{Head, Ty};
use base::ItemId;

impl In<'_> {
    pub(crate) fn has_exact_entries(self) -> bool
        ensures {
            IsTrue result ↔ (
              (ty : Ty)
              → Has self.table.now ty
              → IsExact (seen self.view) self.table.now self.generics.now ty)
        }
    {
        for index in 0..self.table.len() {
            if !self.is_exact(Ty::from_index(index)) {
                return false;
            }
        }
        true
    }

    fn is_exact(self, ty: Ty) -> bool
        requires { Has self.table.now ty }
        ensures {
            IsTrue result
            ↔ IsExact (seen self.view) self.table.now self.generics.now ty
        }
    {
        let lifetimes = self.table.lifetimes_at(ty).len() as u64;
        self.has_exact_counts(
            self.table.head_at(ty),
            lifetimes,
            self.table.children_at(ty),
        )
    }

    fn has_exact_counts(self, head: Head, lifetimes: u64, children: &[Ty]) -> bool
        requires { All (Has self.table.now) children.now × (lifetimes ≤ 4294967295) }
        ensures {
            IsTrue result
            ↔ HasExactCounts
                (seen self.view)
                self.table.now self.generics.now head lifetimes children.now
        }
    {
        match head {
            Head::Impl(id) => match self.view.find(id) {
                Some(item) => lifetimes == lifetime_count(item),
                None => true,
            },
            Head::Apply(index) => match self.first_of(children) {
                Some(trait_id) => self.completes_family(index, lifetimes, trait_id),
                None => true,
            },
            Head::Reference(_) => children.len() == 1,
            Head::Pointer { .. } | Head::MaybeUninit => lifetimes == 0 && children.len() == 1,
            Head::Array => lifetimes == 0 && children.len() == 2,
            Head::Tuple | Head::Function { .. } => lifetimes == 0,
            _ => true,
        }
    }

    fn completes_family(self, index: u32, lifetimes: u64, trait_id: ItemId) -> bool
        requires { lifetimes ≤ 4294967295 }
        ensures { IsTrue result ↔ CompletesFamily (seen self.view) index lifetimes trait_id }
    {
        if let Some(outer) = self.view.find(trait_id)
            && let Some(id) = self.view.family_at(trait_id, index)
            && let Some(family) = self.view.find(id)
        {
            return lifetime_count(outer) + lifetimes == lifetime_count(family);
        }
        true
    }
}
