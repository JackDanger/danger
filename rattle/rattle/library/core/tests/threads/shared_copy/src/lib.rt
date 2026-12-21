// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A borrowed slice can be copied into uninitialized memory, and used again.

#![total]

use core::slice::copy_to_raw;

pub unsafe fn copy_twice(source: &[u8], one: *mut u8, other: *mut u8)
    requires* { specs.rooms_at specs.byte one (length (specs.unlisted source-model)) }
    requires* { specs.rooms_at specs.byte other (length (specs.unlisted source-model)) }
    ensures* { specs.values_at specs.byte one (specs.unlisted source-model) }
    ensures* { specs.values_at specs.byte other (specs.unlisted source-model) }
{
    unsafe {
        copy_to_raw(source, one);
        copy_to_raw(source, other);
    }
}
