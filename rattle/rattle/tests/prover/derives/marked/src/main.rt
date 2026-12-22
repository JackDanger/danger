// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The marks that follow `#[derive(Drop)]` are the derived method's.

#![total]

use std::cell::Cell;
use std::process;

/// Its drop is partial, and may exit.
struct Bell<'a> {
    rings: &'a Cell<u8>,
}

impl Drop for Bell<'_> {
    #[partial]
    #[unconfined]
    fn drop(&mut self) {
        if self.rings.get() == 3 {
            process::exit(2);
        }
        self.rings.set(self.rings.get().wrapping_add(1));
    }
}

/// The crate's mark would ask this drop to end, which a bell's doesn't promise.
#[derive(Drop)]
#[partial]
#[unconfined]
struct Tower<'a> {
    low: Bell<'a>,
    high: Bell<'a>,
    above: Option<Box<Bell<'a>>>,
}

#[partial]
#[unconfined]
fn main() -> u8 {
    let rings = Cell::new(0);
    let tower = Tower {
        low: Bell { rings: &rings },
        high: Bell { rings: &rings },
        above: Some(Box::new(Bell { rings: &rings })),
    };
    drop(tower);
    if rings.get() == 3 { 0 } else { 1 }
}
