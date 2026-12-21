// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A pattern that uses up a linear struct leaves its `_` fields to be dropped with the struct's owner.

use std::cell::Cell;

/// Its drop adds its digit to the log.
struct Loud<'a>(&'a Cell<u32>, u32);

impl Drop for Loud<'_> {
    fn drop(&mut self) {
        note(self.0, self.1);
    }
}

fn note(log: &Cell<u32>, digit: u32) {
    log.set(log.get().wrapping_mul(10).wrapping_add(digit));
}

struct Linear<'a> {
    loud: Loud<'a>,
    left: bool,
    right: bool,
}

fn linear(log: &Cell<u32>, digit: u32) -> Linear<'_> {
    Linear {
        loud: Loud(log, digit),
        left: false,
        right: true,
    }
}

/// Two decisions lead to the last arm.
fn in_shared_arm(log: &Cell<u32>) {
    let it = linear(log, 3);
    match it {
        Linear {
            loud: _,
            left: true,
            right: true,
        } => {}
        Linear {
            loud: _,
            left: true | false,
            right: _,
        } => note(log, 1),
    }
    note(log, 2);
}

fn in_split_arms(log: &Cell<u32>) {
    let it = linear(log, 3);
    match it {
        Linear {
            loud: _,
            left: true,
            right: _,
        } => {}
        Linear {
            loud: _,
            left: false,
            right: _,
        } => note(log, 1),
    }
    note(log, 2);
}

fn in_array(log: &Cell<u32>) {
    let both = [linear(log, 2), linear(log, 3)];
    let [
        Linear {
            loud: _,
            left: _,
            right: _,
        },
        Linear {
            loud: _,
            left: _,
            right: _,
        },
    ] = both;
    note(log, 1);
}

fn beside_a_moving_arm(log: &Cell<u32>) {
    let pair = (linear(log, 2), Loud(log, 3));
    match pair.0 {
        Linear {
            loud: _loud,
            left: true,
            right: _,
        } => {}
        Linear {
            loud: _,
            left: false,
            right: _,
        } => {}
    }
    note(log, 1);
}

fn assigned_again(log: &Cell<u32>) {
    let mut it = linear(log, 2);
    let Linear {
        loud: _,
        left: _,
        right: _,
    } = it;
    note(log, 1);
    it = linear(log, 3);
    let Linear {
        loud: _,
        left: _,
        right: _,
    } = it;
}

fn main() {
    let log = Cell::new(0);
    in_shared_arm(&log);
    assert!(log.replace(0) == 123);
    in_split_arms(&log);
    assert!(log.replace(0) == 123);
    in_array(&log);
    assert!(log.replace(0) == 123);
    beside_a_moving_arm(&log);
    assert!(log.replace(0) == 123);
    assigned_again(&log);
    assert!(log.replace(0) == 123);
}
