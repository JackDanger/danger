// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lends two elements of one slice at once, for as long as the slice is lent.

ghost { from native.List use get_elem?, set };

/// The slice gets back whatever the caller leaves behind each reference.
#[total]
pub unsafe fn pair_mut<'a, T>(all: &'a mut [T], low: usize, high: usize) -> (&'a mut T, &'a mut T)
    requires { low < high × high < length all.old }
    ensures lends_low { get_elem? all.old low ≡ Some result.0.old }
    ensures lends_high { get_elem? all.old high ≡ Some result.1.old }
    ensures writes_back { all.new ≡ set (set all.old low result.0.new) high result.1.new }
{
    let start = all.as_mut_ptr();
    unsafe { (&mut *start.add(low), &mut *start.add(high)) }
}
