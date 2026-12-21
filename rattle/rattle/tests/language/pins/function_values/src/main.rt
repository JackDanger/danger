// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! As a value, a function with a `pin` parameter takes its argument by value.

#![dialect(Rust)]

struct Fixed(u8);

impl !Unpin for Fixed {}

impl Fixed {
    fn plus(pin self, more: &u8) -> u8 {
        self.0 + *more
    }
}

fn number(pin fixed: Fixed) -> u8 {
    fixed.0
}

fn main() {
    let named = number;
    assert!(named(Fixed(1)) == 1);
    assert!(Some(Fixed(2)).map(number) == Some(2));

    let pointer: fn(Fixed, &u8) -> u8 = Fixed::plus;
    assert!(pointer(Fixed(3), &4) == 7);
}
