// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `Cell` is read and written with plain accesses, by one thread at a time.

mod counted;
pub mod lent;
mod token;

use std::cell::{Cell, RefCell};
use std::sync::Mutex;
use std::thread;

#[total]
fn add(cell: &Cell<u8>, amount: u8) {
    cell.set(cell.get().wrapping_add(amount));
}

/// The two may be one cell.
#[total]
fn add_to_both(one: &Cell<u8>, other: &Cell<u8>) {
    add(one, 1);
    add(other, 2);
    one.swap(other);
}

#[total]
fn on_one_thread() -> u8 {
    let (one, other) = (Cell::new(1), Cell::new(5));
    add_to_both(&one, &other);
    add_to_both(&one, &one);
    one.into_inner().wrapping_sub(other.replace(0))
}

/// Each of these has the address of the cell inside it.
fn nested() -> u8 {
    let outer = Cell::new(Cell::new(1));
    let inner = outer.replace(Cell::new(2));
    add(&inner, 1);

    let in_a_cell = Cell::new(RefCell::new(Cell::new(1)));
    let guarded = in_a_cell.replace(RefCell::new(outer.into_inner()));
    if let Ok(cell) = guarded.try_borrow() {
        add_to_both(&*cell, &inner);
    }
    guarded.into_inner().get()
}

fn moved_to_a_thread() -> u8 {
    let cell = Cell::new(1);
    add(&cell, 2);
    let work = move || {
        add(&cell, 5);
        cell
    };
    let (cell, ()) = thread::join(work, || ());
    add(&cell, 2);
    cell.get()
}

fn under_a_lock() -> u8 {
    let locked = Mutex::new(Cell::new(0));
    thread::join(|| add(&*locked.lock(), 9), || add(&*locked.lock(), 11));
    locked.into_inner().get()
}

fn main() -> u8 {
    if !counted::all_hold() {
        return 1;
    }
    on_one_thread().wrapping_add(nested()).wrapping_add(moved_to_a_thread()).wrapping_add(under_a_lock())
}
