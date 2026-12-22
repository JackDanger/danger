// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! References that end inside other values, and what loops keep of loans and invariants.

/// `both` is in memory, and outlasts the loan.
fn outlasting(start: u8) -> u8
    ensures { result ≡ start }
{
    let mut place = start;
    let both = (&mut place, 1u8);
    let seen = &both;
    place
}

fn ignore_maybe(maybe: Option<&mut u8>) {}

fn shortened(long: &u8, is_short: bool) -> u8 {
    let short = 1;
    let mut either = long;
    if is_short {
        either = &short;
    }
    *either
}

struct Twins {
    left: u8,
    right: u8,
    ghost same: { left ≡ right },
}

fn broken_in_a_loop(twins: &mut Twins, mut again: bool) {
    while again {
        twins.left = 1;
        again = false;
    }
    twins.right = twins.left;
}

fn all_of(bytes: &mut [u8]) -> &mut [u8] {
    bytes
}

fn fill(bytes: &mut [u8]) {}

fn lent_across_a_loop(bytes: &mut [u8], mut again: bool) {
    let inner = all_of(bytes);
    while again {
        fill(inner);
        again = false;
    }
    fill(bytes);
}

/// The box's drop gives its reference's last value.
pub fn boxed(start: u8) -> u8
    ensures { result ≡ start }
{
    let mut place = start;
    {
        let held = Box::new(&mut place);
    }
    place
}
