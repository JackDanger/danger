// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A `match` on a type with no values needs a value to be there. These have none.

#[derive(Clone, Copy)]
enum Empty {}

fn no_arms() -> u8 {
    let it: Empty;
    match it {}
}

fn only_a_guard(holds: bool) -> u8 {
    let it: Empty;
    match it {
        _ if holds => 1,
    }
}

fn behind_a_reference() -> u8 {
    let it: &Empty;
    match *it {}
}

fn in_a_closure() -> u8 {
    let pair: (Empty, u8);
    let read = || match pair.0 {};
    read()
}

fn beside_a_test() -> u8 {
    let pair: (Empty, bool);
    match pair {
        (_, true) => 1,
    }
}

// These have one, if they are ever called.

fn given(it: Empty, by_reference: &Empty, pair: &mut (Empty, u8), first: u8) -> u8 {
    match first {
        0 => match it {},
        1 => match *by_reference {},
        _ => match pair.0 {},
    }
}

fn main() {}
