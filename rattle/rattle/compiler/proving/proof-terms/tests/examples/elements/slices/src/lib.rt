// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Arrays and slices, as far as `cat` uses them.

fn keep(bytes: &[u8]) -> &[u8]
    ensures { result.now ≡ bytes.now }
{
    bytes
}

fn fill(bytes: &mut [u8]) {}

fn fill_twice(bytes: &mut [u8]) {
    fill(bytes);
    keep(bytes);
    fill(bytes);
}

fn with_a_buffer() {
    let mut buffer = [0; 4096];
    fill(&mut buffer);
    keep(&buffer);
}

fn lent_twice(is_first: bool) -> usize {
    let (first, second) = ([1u8], [2u8, 3]);
    let mut chosen: &[u8] = &first;
    if !is_first {
        chosen = &second;
    }
    chosen.len()
}

fn of_a_literal(byte: u8) -> u8 {
    let all: &[&u8] = &[&byte];
    *all[0]
}

/// The part that no variable takes stays as it is.
fn front_of(bytes: &mut [u8]) -> &mut [u8]
    requires { 1 ≤ length bytes.old }
    ensures { bytes.new ≡ result.new ++ drop 1 bytes.old }
{
    let (front, _) = bytes.split_at_mut(1);
    front
}
