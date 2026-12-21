// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lookup passes over an impl for a box or a vector whose bound fails. The status is 0 if it does.

#![dialect(Rust)]

trait Wraps {
    fn is_own(&self) -> bool {
        false
    }
}

impl Wraps for u8 {}
impl<T: Wraps> Wraps for Box<T> {}
impl<T: Wraps> Wraps for Vec<T> {}

struct Plain;

impl Plain {
    fn is_own(&self) -> bool {
        true
    }
}

fn main() -> u8 {
    let passes_over = Box::new(Plain).is_own() && Box::new(Box::new(Plain)).is_own();
    let stops = !Box::new(1u8).is_own() && !Box::new(vec![1u8]).is_own();
    !(passes_over && stops) as u8
}
