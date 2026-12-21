// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The arithmetic of signed integers.

mod arithmetic;
mod dividing;
mod mixed;
mod ones;
mod powers;
mod shifts;
mod signs;
mod unchecked;
mod within;

/// Calls a macro with a row for each type: the unsigned type of its width, how a clause names that
/// width, the least that it can be, and the width and the greatest number in code.
macro_rules! each_signed {
    ($rule:ident) => {
        $rule! {
            i8, u8, specs::Numbers::Int::At8, 8, 8, i8::MAX;
            i16, u16, specs::Numbers::Int::At16, 16, 16, i16::MAX;
            i32, u32, specs::Numbers::Int::At32, 32, 32, i32::MAX;
            i64, u64, specs::Numbers::Int::At64, 64, 64, i64::MAX;
            i128, u128, specs::Numbers::Int::At128, 128, 128, i128::MAX;
            isize, usize, specs::Numbers::Int::AtWord, 32,
                if !0usize == 0xffff_ffff { 32 } else { 64 },
                (!0usize / 2) as isize;
        }
    };
}

use each_signed;
