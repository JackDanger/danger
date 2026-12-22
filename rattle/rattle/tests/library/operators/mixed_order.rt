// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! References to two types are ordered as the types are.

#![dialect(Rust)]

use std::cmp::Ordering;

struct Meters(u32);
struct Feet(u32);

impl PartialEq<Feet> for Meters {
    fn eq(&self, other: &Feet) -> bool {
        self.0 * 10 == other.0 * 3
    }
}

impl PartialOrd<Feet> for Meters {
    fn partial_cmp(&self, other: &Feet) -> Option<Ordering> {
        (self.0 * 10).partial_cmp(&(other.0 * 3))
    }
}

fn compared<T: PartialOrd<U>, U>(left: &[T], right: &[U]) -> Option<Ordering> {
    left.iter().partial_cmp(right.iter())
}

fn main() {
    println!("{:?}", compared(&[Meters(3), Meters(1)], &[Feet(10), Feet(4)]));
    println!("{} {}", &Meters(2) > &Feet(6), &mut Meters(2) <= &mut Feet(6));
    println!("{} {:?}", &1 < &2, (&&3u8).max(&&2));
}
