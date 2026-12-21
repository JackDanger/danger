// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What generic code gives of signed numbers' bits.
#![total]

use core::ops::{BitAnd, BitOr, BitXorAssign};

fn both<T: BitAnd<Output = T>>(a: T, b: T) -> T
    ensures { T-BitAnd.gives a b result }
{
    a.bitand(b)
}

pub fn masked() -> i8
    ensures { result ≡ pos 4 }
{
    both(-4i8, 7)
}

pub fn filled() -> i32
    ensures { result ≡ pos 0 -ℤ pos 1 }
{
    BitOr::bitor(-4i32, 3)
}

pub fn flipped() -> isize
    ensures { result ≡ pos 0 -ℤ pos 6 }
{
    let mut word = 5isize;
    word.bitxor_assign(-1);
    word
}
