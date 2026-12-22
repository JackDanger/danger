// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#[derive(Clone, Copy)]
struct Held<level m>(u8);

impl<level m> Held<m> {
    fn more<level n, T: Copy>(self, _it: T) {} //
}

fn two<level m, level n>() {} //

fn paths(held: Held) { // call call _ 2 call 3 _ call 3 4
    two();
    two::<_, 2>();
    Held::<3>::more(held, 0u8);
    Held::<3>::more::<4, _>(held, 0u8);
}

fn methods(held: Held) { // call call _ 1 call _ 2
    held.more::<u8>(0);
    held.more::<1>(0u8);
    held.more::<2, u8>(0);
}

fn annotations(held: Held) { // 1 2
    let _bare: Held = held;
    let _at: Held<1> = held;
    let _pointer: fn<2>() = two;
}
