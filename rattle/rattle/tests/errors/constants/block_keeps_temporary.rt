// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `const` block can't keep a pointer to its own temporary, even if its value isn't `Copy`.

use std::cell::Cell;

#[derive(Drop)]
struct Holder(*const u8);

static BYTE: u8 = 1;

const fn next(number: u8) -> u8 {
    number.wrapping_add(1)
}

const fn aim(holder: &mut Holder) {
    holder.0 = &BYTE;
}

fn of_a_static() -> Holder {
    const { Holder(&BYTE) }
}

fn of_a_literal() -> Holder {
    const { Holder(&7) }
}

fn borrows_and_keeps_nothing() -> Holder {
    const {
        let mut holder = Holder(&next(1));
        aim(&mut holder);
        holder
    }
}

static EMPTY: [u8; 0] = {
    let number = next(1);
    let _none = [&number; 0];
    []
};

fn bad_temporary() -> Holder {
    const { Holder(&next(1)) }
}

fn bad_hidden_field() -> Cell<*const u8> {
    const {
        let number = next(1);
        Cell::new(&raw const number)
    }
}
