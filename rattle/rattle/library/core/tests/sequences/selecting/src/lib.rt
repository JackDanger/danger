// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Code that ends and never panics may select, and a key may read a capture.

#![total]
#![never_panics]

ghost { from Prim.Native.Nat use bit_and };
ghost { from Rattle.core.specs.Sequences.Sort use Moves };
ghost { from Rattle.core.specs.Traits.Cmp use IsSorted, nat_cmp };

pub fn around_the_middle(items: &mut [u32])
    requires { 0 < length items.old }
    ensures { Moves items }
{
    let middle = items.len() / 2;
    items.select_nth_unstable(middle);
}

pub fn greatest_first(items: &mut [u32])
    requires { 0 < length items.old }
{
    items.select_nth_unstable_by(0, |left, right| right.cmp(left));
    items.select_nth_unstable_by_key(0, |item| !*item);
}

pub fn by_bits(items: &mut [u32], mask: u32)
    ensures { IsSorted (λ x y. nat_cmp (bit_and x mask) (bit_and y mask)) items.new }
{
    items.sort_unstable_by_key(|item| *item & mask);
}
