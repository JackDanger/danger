// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Proofs are generated for slicing, struct update, array patterns and a join of `&mut` with `&`.

#[derive(Drop)]
struct Labeled {
    label: Box<u8>,
    value: u8,
}

fn relabel(old: Labeled, label: Box<u8>) -> Labeled
    ensures { result.value ≡ old.value }
{
    Labeled { label, ..old }
}

fn middle(all: &[u8], start: usize, end: usize) -> &[u8]
    requires ordered { start ≤ end }
    requires within { end ≤ length all.now }
    ensures { result.now ≡ drop start (take end all.now) }
{
    &all[start..end]
}

fn rest(all: &mut [u8]) -> &mut [u8]
    requires { 1 ≤ length all.old }
{
    &mut all[1..]
}

fn ends(all: [u8; 3]) -> u8 {
    let [first, .., last] = all;
    first & last
}

fn either(is_first: bool, first: &mut u8, second: &u8) -> u8 {
    let chosen = if is_first { first } else { second };
    *chosen
}

fn main() -> u8
    ensures { result ≡ 255 }
{
    let old = Labeled { label: Box::new(1), value: u8::MAX };
    relabel(old, Box::new(2)).value
}
