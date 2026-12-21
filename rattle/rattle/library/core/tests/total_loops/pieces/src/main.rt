// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Total loops over a slice's steps and lent chunks, with no measure and no proof by hand.
#![total]

/// Defines a function for each iterator, which checks how many items it yields.
macro_rules! counting {
    ($bytes:ident; $($name:ident: $items:expr => $count:expr;)*) => {
        $(fn $name($bytes: &mut [u8]) -> bool {
            let mut count = 0u8;
            for _item in $items {
                count = count.wrapping_add(1);
            }
            count == $count
        })*

        fn are_all_right(bytes: &mut [u8]) -> bool {
            $($name(bytes))&&*
        }
    };
}

counting! {
    bytes;
    stepped: bytes.iter().step_by(2) => 3;
    stepped_range: (0..bytes.len()).step_by(3) => 2;
    stepped_back: bytes.iter().step_by(2).rev() => 3;
    taken_back: bytes.iter().take(2).rev() => 2;
    skipped_back: bytes.iter().skip(1).rev() => 4;
    lent: bytes.chunks_mut(2) => 3;
    lent_back: bytes.chunks_mut(2).rev() => 3;
    lent_exactly: bytes.chunks_exact_mut(2) => 2;
    lent_from_end: bytes.rchunks_mut(4) => 2;
    lent_from_end_back: bytes.rchunks_exact_mut(4).rev() => 1;
    escaped: '\n'.escape_default() => 2;
    once: core::iter::once_with(|| 1u8).chain(core::iter::empty()) => 1;
}

fn main() -> u8 {
    if are_all_right(&mut [4, 4, 0, 7, 0]) {
        0
    } else {
        1
    }
}
