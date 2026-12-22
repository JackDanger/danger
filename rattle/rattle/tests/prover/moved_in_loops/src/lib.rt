// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A loop sets a variable and moves it out under a join that lacks it. The loop's head still has it to drop.

fn more() -> bool {
    true
}

fn spend<T: Drop>(value: T) {}

pub fn in_the_body() {
    let mut held = Box::new(1u8);
    while more() {
        held = Box::new(2);
        spend(held);
    }
}

pub fn with_a_reference(outer: &u8) -> u8 {
    let inner = 1u8;
    let mut held = Box::new(outer);
    while more() {
        held = Box::new(&inner);
        spend(held);
    }
    inner
}

pub fn in_both_arms() {
    let mut held = Box::new(1u8);
    while more() {
        if more() {
            held = Box::new(2);
            spend(held);
        } else {
            held = Box::new(3);
            spend(held);
        }
    }
}

pub fn in_an_inner_loop() {
    let mut held = Box::new(1u8);
    while more() {
        loop {
            held = Box::new(2);
            spend(held);
            if more() {
                break;
            }
        }
    }
}

pub fn in_both_loops() {
    let mut held = Box::new(1u8);
    while more() {
        held = Box::new(2);
        spend(held);
        while more() {
            held = Box::new(3);
            spend(held);
        }
    }
}
