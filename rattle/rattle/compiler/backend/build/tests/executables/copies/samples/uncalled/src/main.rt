// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The tables of a function that is never called take no room.

use codes::{Code, shifted, through};

#[derive(Drop)]
struct Next<T>(T);

impl<T: Code> Code for Next<T> {
    fn code() -> u8 {
        T::code() ^ 1
    }
}

type Four<T> = Next<Next<Next<Next<T>>>>;
type Sixteen<T> = Four<Four<Four<Four<T>>>>;

fn seven(_: u8) -> u8 {
    7
}

#[inline(never)]
fn uncalled() -> u8 {
    through(shifted::<Sixteen<u8>>, 0)
        ^ through(shifted::<Sixteen<u16>>, 1)
        ^ through(shifted::<Sixteen<u32>>, 2)
}

fn main() -> u8 {
    let status = through(seven, 0);
    if status == 7 { status } else { uncalled() }
}
