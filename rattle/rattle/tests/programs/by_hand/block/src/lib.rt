// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A scan by a raw pointer, with only the load proved by hand.

/// Where the first zero is, or the length if there is none.
#[total]
pub fn first_zero(bytes: &[u8]) -> usize
    ensures { specs.IsFirstZero bytes.now result }
{
    let mut index = 0;
    while index < bytes.len() {
        let mut byte = 0;
        'read: {
            byte = unsafe { *bytes.as_ptr().add(index) };
        }
        if byte == 0 {
            break;
        }
        index += 1;
    }
    index
}
