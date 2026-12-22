// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An `async` block may need a lifetime to be `'static`, or two to be the same.

use std::cell::Cell;
use std::mem;

static ONE: u8 = 1;

fn fresh() -> Cell<&'static u8> {
    Cell::new(&ONE)
}

pub async fn gives() -> u8 {
    *async { fresh() }.await.get()
}

pub async fn gives_beside_a_borrow(other: &u8) -> u8 {
    let (cell, same) = async { (fresh(), other) }.await;
    *cell.get() ^ *same
}

pub async fn writes(cell: &Cell<&'static u8>) {
    async { cell.set(&ONE) }.await
}

pub async fn swaps<'a>(first: &mut &'a u8, second: &mut &'a u8) {
    async move { mem::swap(first, second) }.await
}

pub async fn gives_beside_a_type<T: Drop + 'static>(value: T) -> u8 {
    let (cell, _same) = async move { (fresh(), value) }.await;
    *cell.get()
}

pub async fn calls_a_closure(cell: Cell<&'static u8>) {
    let write = move || cell.set(&ONE);
    async move { write() }.await
}
