// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Sets of lines, as values.

ghost { from Rattle.simplify.specs.Checks.Sinking use Numbered };

use crate::sink::{Set, WORDS};

pub const ALL: Set = [u64::MAX; WORDS];

pub fn either(a: Set, b: Set) -> Set {
    [a[0] | b[0], a[1] | b[1]]
}

pub fn both(a: Set, b: Set) -> Set {
    [a[0] & b[0], a[1] & b[1]]
}

pub fn less(a: Set, b: Set) -> Set {
    [a[0] & !b[0], a[1] & !b[1]]
}

pub fn is_empty(a: Set) -> bool {
    a[0] | a[1] == 0
}

pub fn is_same(a: Set, b: Set) -> bool {
    a[0] == b[0] && a[1] == b[1]
}

pub fn least(a: Set) -> Option<usize>
    ensures { Numbered result }
{
    if a[0] != 0 {
        return Some(u64::trailing_zeros(a[0]) as usize);
    }
    if a[1] != 0 {
        return Some(64 + u64::trailing_zeros(a[1]) as usize);
    }
    None
}

pub fn without_least(a: Set) -> Set {
    if a[0] != 0 {
        return [a[0] & (a[0] - 1), a[1]];
    }
    [0, a[1] & a[1].wrapping_sub(1)]
}
