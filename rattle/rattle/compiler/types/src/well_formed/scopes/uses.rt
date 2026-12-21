// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether a type names only earlier witnesses.

ghost {
  from Rattle.types.specs.Internal.Viewing use AreNeeded, IsEarly, UsesAtAll, UsesAtSome, seen
};
ghost { from Rattle.types.specs.Checks.Kinds use UsesBelow };
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Tests use IsTrue };

use super::In;
use crate::well_formed::view::parameter_shows;
use crate::{Head, Ty};

impl In<'_> {
    pub(crate) fn uses_below(self, limit: u64, ty: Ty) -> bool
        requires { Has self.table.now ty }
        ensures {
            IsTrue result
            ↔ UsesBelow (seen self.view) self.table.now self.generics.now limit ty
        }
    {
        self.uses_below_with(&mut Vec::new(), limit, ty)
    }

    /// `needs` has the least limit for each of the first entries. It serves every bound of the table.
    pub(super) fn uses_below_with(self, needs: &mut Vec<u64>, limit: u64, ty: Ty) -> bool
        requires has { Has self.table.now ty }
        requires needs {
            AreNeeded (seen self.view) self.table.now self.generics.now needs.old
        }
        ensures needs {
            AreNeeded
              (seen self.view)
              self.table.now self.generics.now needs.new
        }
        ensures uses {
            IsTrue result
            ↔ UsesBelow (seen self.view) self.table.now self.generics.now limit ty
        }
    {
        if !self.is_early(limit, ty) {
            return false;
        }
        let children = self.table.children_at(ty);
        if self.are_early_leaves(limit, children) {
            return true;
        }
        self.add_needs(needs, ty);
        self.most_needed(needs, children) <= limit
    }

    /// It is no witness parameter at or after `limit`.
    #[inline]
    fn is_early(self, limit: u64, ty: Ty) -> bool
        requires { Has self.table.now ty }
        ensures { IsTrue result ↔ IsEarly self.table.now self.generics.now limit ty }
    {
        !matches!(
            self.table.head_at(ty),
            Head::Parameter(index) if index as u64 >= limit
                && parameter_shows(self.table, self.generics, index as usize).is_some()
        )
    }

    fn are_early_leaves(self, limit: u64, terms: &[Ty]) -> bool
        requires { All (Has self.table.now) terms.now }
        ensures {
            IsTrue result
            → All
                (UsesAtAll
                  (seen self.view)
                  self.table.now self.generics.now limit)
                terms.now
        }
    {
        for it in terms {
            if !self.is_early_leaf(limit, *it) {
                return false;
            }
        }
        true
    }

    fn is_early_leaf(self, limit: u64, ty: Ty) -> bool
        requires { Has self.table.now ty }
        ensures {
            IsTrue result
            → UsesAtAll (seen self.view) self.table.now self.generics.now limit ty
        }
    {
        self.table.children_at(ty).is_empty() && self.is_early(limit, ty)
    }

    /// Children come first, so one pass up the table decides each entry once.
    fn add_needs(self, needs: &mut Vec<u64>, ty: Ty)
        requires has { Has self.table.now ty }
        requires needs {
            AreNeeded (seen self.view) self.table.now self.generics.now needs.old
        }
        ensures needs {
            AreNeeded
              (seen self.view)
              self.table.now self.generics.now needs.new
        }
        ensures enough { ty.index ≤ length needs.new }
    {
        needs.reserve((ty.index() as usize).saturating_sub(needs.len()));
        while needs.len() < ty.index() as usize {
            let next = self.need_of(needs, Ty::from_index(needs.len() as u32));
            needs.push(next);
        }
    }

    fn need_of(self, needs: &[u64], ty: Ty) -> u64
        requires has { Has self.table.now ty }
        requires next { length needs.now ≡ ty.index }
        requires needs { AreNeeded (seen self.view) self.table.now self.generics.now needs.now }
        ensures enough {
            (limit : ℕ)
            → result ≤ limit
            → UsesAtAll (seen self.view) self.table.now self.generics.now limit ty
        }
        ensures least {
            (limit : ℕ)
            → UsesAtSome
                (seen self.view)
                self.table.now self.generics.now limit ty
            → result ≤ limit
        }
    {
        let inside = self.most_needed(needs, self.table.children_at(ty));
        inside.max(self.own_need(ty))
    }

    #[inline]
    fn own_need(self, ty: Ty) -> u64
        requires { Has self.table.now ty }
        ensures {
            (limit : ℕ)
            → (result ≤ limit) ↔ IsEarly self.table.now self.generics.now limit ty
        }
    {
        if let Head::Parameter(index) = self.table.head_at(ty)
            && parameter_shows(self.table, self.generics, index as usize).is_some()
        {
            return index as u64 + 1;
        }
        0
    }

    fn most_needed(self, needs: &[u64], terms: &[Ty]) -> u64
        requires within { All (λ it. it.index < length needs.now) terms.now }
        requires needs { AreNeeded (seen self.view) self.table.now self.generics.now needs.now }
        ensures least {
            (limit : ℕ)
            → All
                (UsesAtSome
                  (seen self.view)
                  self.table.now self.generics.now limit)
                terms.now
            → result ≤ limit
        }
        ensures enough {
            (limit : ℕ)
            → result ≤ limit
            → All
                (UsesAtAll
                  (seen self.view)
                  self.table.now self.generics.now limit)
                terms.now
        }
    {
        let mut most = 0;
        for it in terms {
            most = most.max(needs[it.index() as usize]);
        }
        most
    }
}
