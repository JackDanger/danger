// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each dialect calls the other, and implements its traits.

mod ported;

/// Nothing here says `Drop`, so an impl may not drop `value`.
pub trait Keep {
    fn keep<T>(&self, value: T) -> T;
}

pub fn half(value: u8) -> u8
    requires { value % 2 ≡ 0 }
{
    value / 2
}

#[derive(Drop)]
struct Bin;

/// The other dialect's bounds are ordinary ones, so Rattle writes them out.
impl ported::Discard for Bin {
    fn discard<T: Drop>(&self, _value: T) -> u8 {
        1
    }
}

fn main() -> u8 {
    let shelf = ported::Shelf(Box::new(300));
    shelf.keep(ported::run(&shelf, Bin))
}
