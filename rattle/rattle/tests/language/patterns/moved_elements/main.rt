// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Binding an array's pattern leaves no goal, and moving its elements repeats no comparison.

#![dialect(Rust)]

use std::sync::atomic::{AtomicU32, Ordering};

static COMPARISONS: AtomicU32 = AtomicU32::new(0);

struct Counted;

impl PartialEq for Counted {
    fn eq(&self, _other: &Counted) -> bool {
        COMPARISONS.fetch_add(1, Ordering::AcqRel);
        true
    }
}

#[derive(PartialEq)]
struct Key(Counted);

const KEY: Key = Key(Counted);

fn by_key(pair: [(Key, Box<u8>); 2]) -> u8 {
    match pair {
        [(KEY, first), (KEY | KEY, second)] => *first + *second,
        _ => 0,
    }
}

fn by_number(pair: [(u8, Box<u8>); 2]) -> u8 {
    match pair {
        [(1, first), (2..=5, second)] => *first + *second,
        [(3 | 4, first), _] => *first,
        _ => 0,
    }
}

/// This is too long for one tree of switches.
fn by_alternative(all: [(&str, u8, u8); 9]) -> u8 {
    match all {
        [
            ("left", side, _) | ("right", _, side),
            _,
            _,
            _,
            _,
            _,
            _,
            _,
            _,
        ] => side,
        _ => 0,
    }
}

fn main() {
    assert!(by_key([(KEY, Box::new(1)), (KEY, Box::new(2))]) == 3);
    assert!(COMPARISONS.load(Ordering::Acquire) == 2);

    assert!(by_number([(1, Box::new(1)), (5, Box::new(2))]) == 3);
    assert!(by_number([(4, Box::new(1)), (5, Box::new(2))]) == 1);
    assert!(by_number([(1, Box::new(1)), (6, Box::new(2))]) == 0);

    assert!(by_alternative([("right", 1, 2); 9]) == 2);
    assert!(by_alternative([("neither", 1, 2); 9]) == 0);
}
