// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Patterns that test an array's elements. A pattern's only goal is that no arm is missing.

fn first_or_zero(pair: [Option<u8>; 2]) -> u8 {
    match pair {
        [Some(first), _] => first,
        _ => 0,
    }
}

#[total]
fn first_found(pair: &[Option<u8>; 2]) -> u8 {
    match pair {
        [Some(found), _] | [None, Some(found)] => *found,
        [None, None] => 0,
    }
}

fn clear_small(pair: &mut [Option<u8>; 2]) {
    match pair {
        [Some(first), _] if *first < 3 => *first = 0,
        [_, Some(second)] => *second = 0,
        _ => {}
    }
}

fn on_diagonal(grid: &[[Option<u8>; 2]; 2]) -> u8 {
    let [[Some(top), _], [_, Some(bottom)]] = *grid else {
        return 0;
    };
    top & bottom
}

/// A change to the array forgets what was matched.
fn shifted(pair: &mut [Option<u8>; 2]) {
    while let [Some(first), _] = *pair {
        *pair = [None, Some(first)];
    }
}

/// A loop that leaves the array alone forgets nothing.
fn after_a_loop(all: &[Option<u8>], index: usize) -> u8
    requires { index < length all.now }
{
    match all[index] {
        Some(limit) if {
            let mut count: u8 = 0;
            while count < limit {
                count += 1;
            }
            count == 3
        } => limit,
        _ => 0,
    }
}
