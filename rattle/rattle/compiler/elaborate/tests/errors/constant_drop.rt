// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Each use would run the destructor, which can read what a constant can't.

struct Sets<'a>(&'a mut u8);

impl Drop for Sets<'_> {
    fn drop(&mut self) {
        *self.0 = 1;
    }
}

const SET: u8 = {
    let mut number = 0;
    {
        let _sets = Sets(&mut number);
    }
    number
};

// A `drop` with no body still drops the fields.

struct Holder<'a>(Sets<'a>);

impl Drop for Holder<'_> {
    fn drop(&mut self);
}

enum Lone<'a> {
    Only(Sets<'a>),
}

impl Drop for Lone<'_> {
    fn drop(&mut self);
}

const IN_A_STRUCT: () = {
    let _held = Holder(Sets(&mut 0));
};

const IN_AN_ENUM: () = {
    let _held = Lone::Only(Sets(&mut 0));
};

const IN_A_CELL: () = {
    let mut number = 0;
    let _held = core::cell::Cell::new(Sets(&mut number));
};

fn main() -> u8 {
    SET
}
