// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 24

#![dialect(Rust)]

#[derive(Debug)]
struct Bounded<T: Copy>(T);

impl<T: Copy> Bounded<T> {
    fn count<const N: usize>(&self) -> usize { N }
    fn twice<const N: usize>(&self) -> usize { 2 * self.count::<N>() }
}

fn main() -> u8 {
    let (list, it) = (vec![1usize, 2, 3], Bounded(7u8));
    (list[0] + list[1..][1] + it.twice::<5>() + format!("{it:?}").len()) as u8
}
