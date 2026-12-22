// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which rule takes what another macro passes on. It returns the number of the first wrong choice.

macro_rules! is_expression {
    ($whole:expr) => { true };
    ($($token:tt)*) => { false };
}

macro_rules! takes_block {
    ($block:block after $($prefix:tt)*) => { is_expression!($($prefix)* $block) };
}

macro_rules! is_dollar_crate {
    ($crate) => { true };
    ($token:tt) => { false };
    () => { is_dollar_crate!($crate) };
}

fn main() -> u8 {
    let are_right = [
        takes_block!({ 0 } after return),
        takes_block!({ 0 } after break),
        takes_block!({ 0 } after break 'outer),
        takes_block!({ 0 } after 1..),
        takes_block!({ 0 } after || return),
        takes_block!({ 0 } after if ready),
        !takes_block!({} after Point),
        !takes_block!({} after Point::<u8>),
        is_dollar_crate!(),
        !is_dollar_crate!(crate),
    ];

    let mut index: u8 = 0;
    while (index as usize) < are_right.len() {
        if !are_right[index as usize] {
            return index + 1;
        }
        index += 1;
    }
    0
}
