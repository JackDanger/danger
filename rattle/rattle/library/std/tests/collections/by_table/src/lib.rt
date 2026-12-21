// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A sort's closure may require what holds of the slice's items.

#![total]
#![never_panics]

use std::cmp::Ordering;

ghost { from Rattle.core.specs.Sequences.Slice use HasAt };
ghost { from Rattle.core.specs.Traits.Cmp use IsSorted, nat_cmp };
ghost { from native.List use get_or };

pub fn by_comparing(places: &mut [usize], keys: &[u32])
    requires { (i : ℕ) (place : ℕ) → HasAt places.old i place → place < length keys.now }
{
    places.sort_by(|left, right| keys[*left].cmp(&keys[*right]));
}

pub fn by_key(places: &mut [usize], keys: &[u32])
    requires { (i : ℕ) (place : ℕ) → HasAt places.old i place → place < length keys.now }
    ensures { IsSorted (λ x y. nat_cmp (get_or keys.now x 0) (get_or keys.now y 0)) places.new }
{
    places.sort_unstable_by_key(|place| keys[*place]);
}

pub fn passed_on<T, F>(items: &mut [T], compare: F)
where
    F: FnMut(&T, &T) -> Ordering + Unconditional + Drop,
{
    items.sort_by(compare);
}
