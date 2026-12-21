// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Eight Booleans, as a comparison gives them.

use crate::Set;
use core::marker::Model;
use core::ops::{BitAnd, Not};
use core::simd::prelude::*;

ghost { from Rattle.core.specs.Numbers.Simd use bools };
ghost { from Rattle.lanes.specs.Lanes use Any, Lanes, flags_of };
ghost { from native.Bool use ltb };

#[derive(Clone, Copy)]
pub struct Flags {
    pub(crate) mask: mask32x8,
    ghost has_eight: { length (bools mask) ≡ 8 },
}

impl Model for Flags {
    ghost Value = { Lanes Bool };
    ghost Flags = { λ mask. flags_of (bools mask) };
}

impl Flags {
    #[inline(always)]
    pub fn all(flag: bool) -> Flags
        ensures { result ≡ λ _. flag }
    {
        Flags {
            mask: mask32x8::splat(flag),
        }
    }

    #[inline(always)]
    pub fn any(self) -> bool
        ensures { cond result (Any self) ((i : ℕ) → self i ≡ false) }
    {
        self.mask.any()
    }

    #[inline(always)]
    pub fn lanes(self) -> Set
        ensures { result ≡ λ i. ltb i 8 && self i }
    {
        Set(self.mask.to_bitmask() as u32)
    }
}

impl Not for Flags {
    type Output = Flags;
    ghost gives = { λ a result. result ≡ λ i. not (a i) };

    #[inline(always)]
    fn not(self) -> Flags {
        Flags { mask: !self.mask }
    }
}

impl BitAnd for Flags {
    type Output = Flags;
    ghost gives = { λ a b result. result ≡ λ i. a i && b i };

    #[inline(always)]
    fn bitand(self, other: Flags) -> Flags {
        Flags {
            mask: self.mask & other.mask,
        }
    }
}
