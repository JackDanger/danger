// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A total crate may compare types that derive both orders.

#![dialect(Rust)]
#![total]

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Level {
    Low,
    High(u8),
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Point(u8, Level);

fn is_lower(one: Level, other: Level) -> bool {
    one < other
}

fn is_before<T: PartialOrd>(one: &T, other: &T) -> bool {
    one < other
}

fn main() -> u8 {
    let (first, second) = (Point(1, Level::High(2)), Point(1, Level::High(3)));
    if is_lower(Level::Low, Level::High(0)) && first < second && is_before(&first, &second) {
        0
    } else {
        1
    }
}
