// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which locals stay in vector registers.

ghost {
  from Rattle.flat.specs.Internal.Operating.Vectors use
    four_words, pair_home, two_words, vector_home
};
ghost { from RattleLemmas.Tests use IsTrue };

use crate::data::Type;
use crate::data::halves::{FOUR_WORDS, PAIR};
use crate::data::vectors::{HOME, TWO_WORDS, suits};
use layout::Layouts;
use mir::{List, Ty};

pub fn has_lanes(layouts: &Layouts<'_>, types: List<'_, Ty>) -> bool {
    for ty in types {
        if let Some(shape) = layouts.shape(ty)
            && let layout::Kind::Simd(_) = layouts.kind(shape)
        {
            return true;
        }
    }
    false
}

pub fn is_whole(layouts: &Layouts<'_>, declared: Ty, ty: Type, has_lanes: bool) -> bool
    ensures { IsTrue result → IsTrue has_lanes }
{
    if has_lanes
        && let Some(shape) = layouts.shape(declared)
    {
        suits(layouts, shape, ty.size)
    } else {
        false
    }
}

#[inline(always)]
#[total]
pub fn is_vector(ty: Type, is_whole: bool) -> bool
    ensures { IsTrue result → IsTrue is_whole × (ty ≡ two_words) }
{
    is_whole && ty == TWO_WORDS
}

#[inline(always)]
#[total]
pub fn is_pair(ty: Type, is_whole: bool) -> bool
    ensures { IsTrue result → IsTrue is_whole × (ty ≡ four_words) }
{
    is_whole && ty == FOUR_WORDS
}

/// Whether values of the first type are kept in a room of the second.
#[inline(always)]
#[total]
pub fn has_pair(ty: Type, kept: Type) -> bool
    ensures pair { IsTrue result → (ty ≡ four_words) × (kept ≡ pair_home) }
    ensures other { result ≡ false → ¬ ((ty ≡ four_words) × (kept ≡ pair_home)) }
{
    ty == FOUR_WORDS && kept == PAIR
}

#[inline(always)]
#[total]
pub fn variable_type(ty: Type, is_vector: bool, is_pair: bool) -> Type
    ensures { result ≡ cond is_vector vector_home (cond is_pair pair_home ty) }
{
    if is_vector {
        HOME
    } else if is_pair {
        PAIR
    } else {
        ty
    }
}
