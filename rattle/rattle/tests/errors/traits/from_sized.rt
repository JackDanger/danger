// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A crate's own `from_sized` runs only at run time, as in `language/tails`. An item is refused exactly if its name has `bad`.

use std::object::{BoxDyn, FromSized, Table};

trait Shape {
    fn area(&self) -> u8;
}

#[derive(Drop)]
struct Square(u8);

impl Shape for Square {
    fn area(&self) -> u8 {
        self.0
    }
}

#[derive(Drop)]
struct Side(u8);

impl<D> FromSized<Side> for BoxDyn<D> {
    type Value = Square;
    type Bounds = D;

    ghost coerces = { λ _ _ _. ⊤ };

    fn from_sized(source: Side, table: Table<Square, D>) -> BoxDyn<D> {
        FromSized::from_sized(Box::new(Square(source.0)), table)
    }
}

static BAD_STATIC: Box<dyn Shape + Drop + Sync> = Side(1);
const BAD_CONSTANT: Box<dyn Shape + Drop> = Side(2);

const fn bad_function() -> Box<dyn Shape + Drop> {
    Side(3)
}

const fn borrowed(square: &Square) -> &dyn Shape {
    square
}
