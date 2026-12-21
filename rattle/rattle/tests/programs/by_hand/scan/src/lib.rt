// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Walks a slice by a raw pointer, in a loop.

#[cfg(test)]
mod tests;

/// Where the first zero is, or the length if there is none.
#[total]
pub fn first_zero(bytes: &[u8]) -> usize
    ensures { specs.IsFirstZero bytes.now result }
{
    let start = bytes.as_ptr();
    let len = bytes.len();
    let mut index = 0;
    while index < len {
        if unsafe { *start.add(index) } == 0 {
            break;
        }
        index += 1;
    }
    index
}
