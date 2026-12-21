// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= 70 70 70 12 11 13 01 02 03 06 05 04 07 08 09 03 02 01 33 33 35 01 returns 17

mod support;
use support::*;

type Long = (u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, L, L, L);

static TABLE: (u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8) = (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17);

fn long(first: u32) -> Long {
    (0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, L(first), L(first + 1), L(first + 2))
}
fn clones() {
    let all = long(1);
    let copy = all.clone();
    let _moved = copy.16;
}
fn never_assigns() {
    let mut x = [long(7)];
    x[if y() { return } else { 0 }] = (0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, L(4), L(5), L(6));
}
fn parameters() {
    let f = |_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _a, _| {};
    f(0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, L(1), L(2), L(3));
}
fn sum(a0: u8, a1: u8, a2: u8, a3: u8, a4: u8, a5: u8, a6: u8, a7: u8, a8: u8, a9: u8, a10: u8, a11: u8, a12: u8, a13: u8, a14: u8, a15: u8, a16: u8, a17: u8) -> u8 {
    a16 + a17
}
fn call<F: Fn(u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8) -> u8>(f: &F) -> u8 {
    f(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17)
}
fn main() -> u8 {
    clones();
    never_assigns();
    parameters();
    let (.., a, b) = TABLE;
    say((a + b) as u32);
    say(call(&sum) as u32);
    let (mut x, mut z, mut rest) = (0, 0, 0);
    (rest, rest, rest, rest, rest, rest, rest, rest, rest, rest, rest, rest, rest, rest, rest, rest, rest, rest, rest, rest, rest, rest, rest, rest, rest, rest, rest, rest, rest, rest, rest, rest, rest, x, z) = (0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 30u8, 5u8);
    say((x + z + rest) as u32);
    say((TABLE < (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18)) as u32);
    TABLE.17
}
