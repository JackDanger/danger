// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reading a type at an instance.

ghost { from Rattle.borrowck.specs.Internal.Known.Scopes use Covers, Fits, under };
ghost { from Rattle.known.specs.Witnesses use witnesses_in, witnesses_in_all };
ghost { from Rattle.types.specs.Table use Has, node_at };
ghost { from RattleLemmas.Quantifiers use All };

use crate::regions::Instance;
use known::Home;
use types::{Lifetime, Ty};

/// A type's children, which are read at this instance. So are its lifetimes, below.
#[inline]
pub fn parts<'a>(home: Home<'a>, ty: Ty, instance: &Instance) -> &'a [Ty]
    requires has { Has home.table.now ty }
    requires fits { Fits instance.now home ty }
    ensures value { result.now ≡ (node_at home.table.now ty).children }
    ensures has { All (Has home.table.now) result.now }
    ensures earlier { All (λ part. part.index < ty.index) result.now }
    ensures witnesses {
        witnesses_in_all home.table.now home.generics.now result.now
        ≤ witnesses_in home.table.now home.generics.now ty
    }
    ensures each {
        All
          (λ part.
            witnesses_in home.table.now home.generics.now part
            ≤ witnesses_in home.table.now home.generics.now ty)
          result.now
    }
    ensures fits {
        All (Fits (under instance.now (node_at home.table.now ty).head) home) result.now
    }
{
    home.table.children_at(ty)
}

#[inline]
pub fn lifetimes<'a>(home: Home<'a>, ty: Ty, instance: &Instance) -> &'a [Lifetime]
    requires has { Has home.table.now ty }
    requires fits { Fits instance.now home ty }
    ensures value { result.now ≡ (node_at home.table.now ty).lifetimes }
    ensures covers { All (Covers instance.now) result.now }
{
    home.table.lifetimes_at(ty)
}
