// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A pointer in a field or in a closure has the default contract.

#[derive(Drop)]
pub struct Stepper(fn(u8) -> u8, u8);

pub fn beside_a_field(stepper: Stepper, step: fn(u8) -> u8) {}

fn same(byte: u8) -> u8 {
    byte
}

/// Its author gives the loop's invariant, and isn't asked for the pointer's contract.
pub fn in_a_closure(mut byte: u8) {
    let step: fn(u8) -> u8 = same;
    let twice = |it: u8| step(step(it));
    while byte > 0 {
        byte = twice(byte);
    }
}

/// A callee's own type is no pointer.
pub fn beside_a_callee(step: fn(u8) -> u8, byte: u8) -> u8 {
    same(byte)
}
