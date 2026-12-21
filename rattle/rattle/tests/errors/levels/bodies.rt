// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#[derive(Clone, Copy)]
struct Held<level m, T>(T);

fn many<level l, level m, level n>() logic l {}

impl<level m> Held<m, u8> {
    fn more<level n, T: Copy>(&self, _it: T) where n >= m {}
}

fn calls<level m>(held: Held<m, u8>) {
    many::<_, m, { m + 1 }>();
    many();
    held.more::<m, _>(0u8);
    held.more::<m>(0u8);
    held.more::<u8>(0u8);
    Held::<m, u8>::more::<_, u8>(&held, 0u8);
    let _inferred: Held<_, u8> = Held::<2, u8>(0);
    let _pointer: fn<_>() = many;
}

fn too_few<level m>() {
    many::<_, m>();
}

fn too_many<level m>(held: Held<m, u8>) {
    held.more::<m, m, u8>(0u8);
}

fn main() -> u8 {
    0
}
