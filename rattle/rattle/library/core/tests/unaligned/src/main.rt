// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes and reads a number at an odd address, and selects by it.

#![total]

use core::operations::{addr, load_unaligned, select, store_unaligned, with_addr};

fn main() -> u8
    ensures { result ≡ 7 }
{
    let mut word: u32 = 0;
    let start = &raw mut word as *mut u16;
    unsafe {
        let odd = with_addr(start, addr(start) + 1);
        store_unaligned(odd, 0x0102);
        select(load_unaligned(odd) == 0x0102, 7, 9)
    }
}
