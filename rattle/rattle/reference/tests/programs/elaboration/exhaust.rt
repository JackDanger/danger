// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= 01 02 03 03 returns 0

mod support;
use support::*;

enum V {}
fn a(x: i8) -> u32 {
    match x {
        -128..=-1 => 1,
        0 => 2,
        1..=127 => 3,
    }
}
fn b(x: (bool, Option<u8>)) -> u32 {
    match x {
        (true, _) => 1,
        (_, None) => 2,
        (false, Some(0..=199) | Some(200..=255)) => 3,
    }
}
fn t() {
    say(a(-5));
    say(a(0));
    say(a(7));
    say(b((false, Some(201))));
}
fn main() -> u8 {
    t();
    0
}
