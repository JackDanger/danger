// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Another crate's pointer coerces, calls and drops as a `Box` does.

use pointer::Owner;
use std::sync::atomic::{AtomicU32, Ordering};

trait Shape {
    fn sides(&self) -> u8;
}

#[derive(Drop)]
struct Triangle;

impl Shape for Triangle {
    fn sides(&self) -> u8 {
        3
    }
}

struct Polygon<'a> {
    sides: u8,
    drops: &'a AtomicU32,
}

impl Shape for Polygon<'_> {
    fn sides(&self) -> u8 {
        self.sides
    }
}

impl Drop for Polygon<'_> {
    fn drop(&mut self) {
        self.drops.fetch_add(1, Ordering::AcqRel);
    }
}

fn count_sides(drops: &AtomicU32) -> u8 {
    let empty: Owner<dyn Shape + Drop> = Owner::new(Triangle);
    let borrowing: Owner<dyn Shape + Drop + '_> = Owner::new(Polygon { sides: 39, drops });
    empty.sides().wrapping_add(borrowing.sides())
}

fn main() -> u8 {
    let drops = AtomicU32::new(0);
    let sides = count_sides(&drops);
    if drops.load(Ordering::Acquire) == 1 { sides } else { 0 }
}
