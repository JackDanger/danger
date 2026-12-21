// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use crate::{Keep, half};

pub trait Discard {
    fn discard<T>(&self, value: T) -> u8;
}

pub struct Shelf(pub Box<u32>);

impl Keep for Shelf {
    fn keep<T>(&self, value: T) -> T {
        value
    }
}

/// The call to `half` still needs a proof, which the test before it makes easy.
pub fn run<D: Discard>(shelf: &Shelf, bin: D) -> u8 {
    let low = *shelf.0 as u8;
    if low % 2 == 0 { half(low) + bin.discard(Shelf(Box::new(0))) } else { 0 }
}
