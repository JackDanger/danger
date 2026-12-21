// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A container has a destructor if its items do, and an explicit one for when they are linear.

use core::mem;

struct Ring<T> {
    items: Vec<T>,
}

/// The newest item goes first.
impl<T: Drop> Drop for Ring<T> {
    fn drop(&mut self) {
        self.items.pop();
    }
}

impl<T> Ring<T> {
    fn destroy_empty(mut self)
        requires { length self.items ≡ 0 }
    {
        let items = mem::replace(&mut self.items, Vec::new());
        unsafe { mem::forget_linear(self) };
        items.destroy_empty();
    }
}

struct Ticket(u8);

fn main() -> u8 {
    let mut ring = Ring { items: Vec::new() };
    ring.items.push(Ticket(7));
    let Ticket(number) = ring.items.remove(0);
    ring.destroy_empty();
    number
}
