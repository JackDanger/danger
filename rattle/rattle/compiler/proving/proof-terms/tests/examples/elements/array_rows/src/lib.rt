// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An associated type that takes a type, where an impl gives an array. Its bound's impl takes the length.

pub trait Fill {
    type Row<X: Copy>: Drop;

    fn fill<X: Copy>(it: X) -> Self::Row<X>;
}

impl Fill for bool {
    type Row<X: Copy> = [X; 3];

    fn fill<X: Copy>(it: X) -> [X; 3] {
        [it; 3]
    }
}

fn filled<F: Fill>(byte: u8) -> F::Row<u8> {
    F::fill(byte)
}

pub fn last(byte: u8) -> u8 {
    filled::<bool>(byte)[2]
}
