// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Code that always ends and never panics can use an `Rc` and the cells.

#![total]
#![never_panics]

use std::cell::{Cell, OnceCell};
use std::rc::Rc;

pub fn changes_a_copy(first: u8) -> (u8, u8)
    ensures { result.0 ≡ 2 }
    ensures { result.1 ≡ first }
{
    let mut changed = Rc::new(first);
    let kept = changed.clone();
    *Rc::make_mut(&mut changed) = 2;
    (*changed, *kept)
}

pub fn counts(count: &Cell<u8>) -> Cell<u8> {
    count.update(|it| it.wrapping_add(1));
    count.clone()
}

pub fn exchanges_through_a_cell<T>(place: &mut T, value: T) -> T {
    Cell::from_mut(place).replace(value)
}

pub fn copies(cell: &OnceCell<u8>) -> OnceCell<u8> {
    cell.clone()
}

pub fn gets_it_back(cell: &OnceCell<u8>, value: u8) -> u8
    ensures { result ≡ value }
{
    match cell.set(value) {
        Ok(()) => value,
        Err(refused) => refused,
    }
}
