// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each step of a `zip` from the back ends, and never panics.

#[total]
pub fn last_pair(left: &[u8], right: &[u8]) -> Option<(u8, u8)> {
    let (one, other) = left.iter().zip(right.iter()).next_back()?;
    Some((*one, *other))
}

#[partial]
#[never_panics]
pub fn last_difference(left: &[u8], right: &[u8]) -> Option<u8> {
    for (one, other) in left.iter().zip(right.iter()).rev() {
        if *one != *other {
            return Some(*one);
        }
    }
    None
}
