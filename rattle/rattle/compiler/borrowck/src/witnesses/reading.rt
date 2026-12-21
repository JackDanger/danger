// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the items say of bounds and witnesses.

ghost {
  from Rattle.borrowck.specs.Internal.Known.Reading use
    ArePartsOf, IsAskedAt, IsHomeOf, IsWitnessIn, asked_of_impl
};
ghost { from Rattle.borrowck.specs.Internal.Known.Scopes use Fits, IsWritten };
ghost { from Rattle.borrowck.specs.Internal.Known.Witnesses use IsTraitOf };
ghost { from Rattle.known.specs.Scopes use CanRead, IsDeclaredIn, reach, seen };
ghost { from Rattle.known.specs.Witnesses use IsBound };
ghost { from Rattle.known.specs.World use Describes, IsImpl, IsTrait, IsUsable };
ghost {
  from Rattle.types.specs.Checks.Kinds use
    IsPlain, asked_at, impl_shows, part_shows, shows, trait_in
};
ghost { from Rattle.types.specs.Table use Has };
ghost { from Rattle.types.types use table-Ty as Ty };
ghost { from RattleLemmas.Options use IfSome, IsSome };
ghost { from RattleLemmas.Tests use IsFalse };

use crate::context::{Home, Scope, homes};
use crate::regions::Instance;
use crate::witnesses::Written;
use base::ItemId;
use types::{Head, Impl, Item, ItemKind, Parameter, Part, Ty};

/// The bound of a parameter that is a witness.
#[inline]
pub fn asked_bound(scope: &Scope<'_>, item: &Item, parameter: u32) -> Option<Ty>
    requires { IsUsable (reach scope.now) item.now }
    ensures bound { IfSome result (IsAskedAt (seen scope.now) item.now parameter) }
    ensures none { result ≡ None → asked_at item.now parameter ≡ None }
{
    match item.generics().parameters().get(parameter as usize)? {
        Parameter::Witness(bound) => Some(*bound),
        _ => None,
    }
}

/// The bound of a trait's part that is a witness.
pub fn bound_of_part<'a>(scope: &Scope<'a>, trait_id: ItemId, index: u32) -> (Home<'a>, Ty)
    requires known { IsTrait (reach scope.now) trait_id }
    requires part { IsSome (part_shows (seen scope.now) trait_id index) }
    ensures reads { CanRead scope.now result.0 result.1 × IsDeclaredIn result.0 }
    ensures home { IsHomeOf (seen scope.now) trait_id result.0 }
    ensures bound { IsBound (seen scope.now) result.0.table.now result.0.generics.now 0 result.1 }
    ensures shows {
        trait_in result.0.table.now result.1 ≡ part_shows (seen scope.now) trait_id index
    }
{
    let (item, it) = scope.items.trait_item(trait_id);
    let Part::Witness(bound) = it.parts()[index as usize] else {
        unreachable!()
    };
    (scope.home_of(item), bound)
}

/// The bound that an impl of a trait implements.
pub fn header_of<'a>(scope: &Scope<'a>, id: ItemId) -> (Home<'a>, Ty)
    requires known { IsImpl (reach scope.now) id }
    requires of_trait { IsSome (impl_shows (seen scope.now) id) }
    ensures reads { CanRead scope.now result.0 result.1 × IsDeclaredIn result.0 }
    ensures home { IsHomeOf (seen scope.now) id result.0 }
    ensures bound { IsBound (seen scope.now) result.0.table.now result.0.generics.now 0 result.1 }
    ensures shows { trait_in result.0.table.now result.1 ≡ impl_shows (seen scope.now) id }
{
    header_in(scope, id, scope.items.item(id))
}

/// The same, of an impl that has been looked up.
#[inline]
pub fn header_in<'a>(scope: &Scope<'a>, id: ItemId, item: &'a Item) -> (Home<'a>, Ty)
    requires known { IsImpl (reach scope.now) id }
    requires of_trait { IsSome (impl_shows (seen scope.now) id) }
    requires found { Describes (reach scope.now) id item.now }
    ensures reads { CanRead scope.now result.0 result.1 × IsDeclaredIn result.0 }
    ensures home { IsHomeOf (seen scope.now) id result.0 }
    ensures bound { IsBound (seen scope.now) result.0.table.now result.0.generics.now 0 result.1 }
    ensures shows { trait_in result.0.table.now result.1 ≡ impl_shows (seen scope.now) id }
{
    let ItemKind::Impl(it) = item.kind() else {
        unreachable!()
    };
    (scope.home_of(item), it.implements().unwrap())
}

/// What an impl gives for a part of its trait that is a witness.
pub fn witness_of_impl<'a>(scope: &Scope<'a>, id: ItemId, index: u32) -> (Home<'a>, Ty)
    requires known { IsImpl (reach scope.now) id }
    requires part { IsSome (asked_of_impl (seen scope.now) id index) }
    ensures reads { CanRead scope.now result.0 result.1 × IsDeclaredIn result.0 }
    ensures home { IsHomeOf (seen scope.now) id result.0 }
    ensures shows {
        shows (seen scope.now) result.0.table.now result.0.generics.now result.1
        ≡ asked_of_impl (seen scope.now) id index
    }
{
    let (item, it) = scope.items.impl_item(id);
    (scope.home_of(item), find_witness(it, index))
}

fn find_witness(it: &Impl, index: u32) -> Ty
    requires { (found : Ty) × IsWitnessIn it.now index found }
    ensures { IsWitnessIn it.now index result }
{
    for &(part, witness) in it.witnesses() {
        if part == index {
            return witness;
        }
    }
    unreachable!()
}

/// The arguments that a witness is written with.
#[inline]
pub fn written_in<'a>(
    scope: &Scope<'_>,
    home: Home<'a>,
    witness: Ty,
    within: Instance,
) -> Written<'a>
    requires reads { CanRead scope.now home witness }
    requires fits { Fits within home witness }
    ensures reads { IsWritten scope.now result }
    ensures parts { ArePartsOf home witness within result }
{
    Written {
        home,
        within,
        lifetimes: homes::lifetimes(home, witness, &within),
        terms: homes::parts(home, witness, &within),
    }
}

pub fn trait_of<'a>(scope: &Scope<'a>, home: Home<'_>, bound: Ty) -> &'a Item
    requires reads { CanRead scope.now home bound }
    requires bound {
        (missing : ℕ) × IsBound (seen scope.now) home.table.now home.generics.now missing bound
    }
    ensures found { IsTraitOf (seen scope.now) home.table.now bound result.now }
    ensures known { IsTrait (reach scope.now) result.now.path.id }
    ensures describes { Describes (reach scope.now) result.now.path.id result.now }
    ensures count { 1 < length result.now.generics.parameters }
{
    let Head::Bound { trait_id, .. } = scope.head(home, bound) else {
        unreachable!()
    };
    scope.items.item(trait_id)
}

pub fn is_on_family(scope: &Scope<'_>, bound: Ty) -> bool
    requires has { Has scope.now.table.now bound }
    requires bound { IsBound (seen scope.now) scope.now.table.now scope.now.generics.now 0 bound }
    ensures {
        IsFalse result → IfSome (trait_in scope.now.table.now bound) (IsPlain (seen scope.now))
    }
{
    let item = trait_of(scope, scope.home(), bound);
    item.generics().inherited() > 0
}
