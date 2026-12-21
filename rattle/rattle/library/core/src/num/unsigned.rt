// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The arithmetic of unsigned integers.

mod arithmetic;
mod carrying;
mod dividing;
pub(super) mod logarithms;
mod mixed;
mod ones;
mod places;
mod powers;
mod roots;
mod shifts;
mod unchecked;

/// Calls a macro with a row for each type: the signed type of its width, how a clause names that
/// width, the least that it can be, and the width and half of it in code.
macro_rules! each_unsigned {
    ($rule:ident) => {
        $rule! {
            u8, i8, specs::Numbers::Int::At8, 8, 8, 4;
            u16, i16, specs::Numbers::Int::At16, 16, 16, 8;
            u32, i32, specs::Numbers::Int::At32, 32, 32, 16;
            u64, i64, specs::Numbers::Int::At64, 64, 64, 32;
            u128, i128, specs::Numbers::Int::At128, 128, 128, 64;
            usize, isize, specs::Numbers::Int::AtWord, 32,
                if !0usize == 0xffff_ffff { 32 } else { 64 },
                if !0usize == 0xffff_ffff { 16 } else { 32 };
        }
    };
}

use each_unsigned;
