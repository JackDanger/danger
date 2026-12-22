// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Resizing a small block where it is.

use core::operations::addr;
use super::{MIN_BLOCK, is_small};
use crate::stack::Block;
use crate::{page, segment, size};

/// A block may have more room than was asked for. This is null if that isn't enough, or if
/// a bin of smaller blocks would save half of it.
#[inline]
pub unsafe fn extend(block: *mut u8, size: usize, new_size: usize, align: usize) -> *mut u8
    ghost prefix: { specs.allocator.Prefix }
    requires { specs.IsAlignment align × prefix.size ≤ new_size × size ≤ specs.alloc.max_block }
    requires* { specs.growing.in_heaps prefix align block size }
    ensures* { specs.growing.grown (specs.growing.in_heaps prefix align) block size result new_size }
{
    if size == 0 {
        return 0 as *mut u8;
    }
    if new_size == 0 {
        return 0 as *mut u8;
    }
    if !is_small(new_size, align) {
        return 0 as *mut u8;
    }

    unsafe {
        let page = segment::page_of(segment::of(block), block);
        let first = if size::is_natural(align) {
            block as *mut Block
        } else {
            page::block_of(page, block)
        };
        let room = (*page).block_size - (addr(block) - addr(first));
        if new_size > room {
            return 0 as *mut u8;
        }
        if new_size < size {
            if 2 * (new_size + MIN_BLOCK) <= room {
                return 0 as *mut u8;
            }
        }
    }
    block
}
