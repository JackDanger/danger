// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An associated type that takes a type and is `Clone`, where each impl builds on that type.

#[derive(Clone, Drop)]
pub struct Held<X>(X);

pub trait Hold {
    type Of<X: Copy>: Clone + Drop;

    fn hold<X: Copy>(it: X) -> Self::Of<X>;
}

impl Hold for bool {
    type Of<X: Copy> = Option<X>;

    fn hold<X: Copy>(it: X) -> Option<X> {
        Some(it)
    }
}

impl Hold for char {
    type Of<X: Copy> = Held<X>;

    fn hold<X: Copy>(it: X) -> Held<X> {
        Held(it)
    }
}

impl Hold for u8 {
    type Of<X: Copy> = [X; 2];

    fn hold<X: Copy>(it: X) -> [X; 2] {
        [it; 2]
    }
}

fn held_again<H: Hold>(byte: u8) -> H::Of<u8> {
    H::hold(byte).clone()
}

pub fn each(byte: u8) -> (Option<u8>, Held<u8>, [u8; 2]) {
    (
        held_again::<bool>(byte),
        held_again::<char>(byte),
        held_again::<u8>(byte),
    )
}
