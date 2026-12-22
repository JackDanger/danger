// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A block that grows keeps its bytes and its alignment, and one that can't grow is left as it was.

use core::operations::{addr, load, store, with_addr};
use std::alloc::{Allocator, Global};

unsafe fn byte(block: *mut u8, index: usize) -> *mut u8 {
    unsafe { with_addr(block, addr(block) + index) }
}

fn grow_through(sizes: [usize; 7], align: usize) {
    let Ok(mut block) = Global.allocate(0, align) else { panic!() };
    let mut size = 0;
    for new_size in sizes {
        unsafe {
            for too_large in [(1 << 47) - (1 << 24), 1 << 60, !0] {
                assert!(Global.reallocate(block, size, too_large, align).is_err());
            }
            let Ok(grown) = Global.reallocate(block, size, new_size, align) else { panic!() };
            block = grown;
            assert!(addr(block) % align == 0);
            for index in 0..size {
                assert!(load(byte(block, index)) == (index % 251) as u8);
            }
            for index in size..new_size {
                store(byte(block, index), (index % 251) as u8);
            }
        }
        size = new_size;
    }
    unsafe { Global.deallocate(block, size, align) }
}

fn main() -> u8 {
    // Later rounds find the blocks that earlier ones freed.
    for align in [1, 8, 8, 8, 32, 4096, 8192, 1 << 21] {
        grow_through([100, 300000, 300000, 300001, 500000, 1 << 20, 3 << 20], align);
    }
    0
}
