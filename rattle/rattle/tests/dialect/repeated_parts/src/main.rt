// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A stored witness's parts repeat, but for the lifetimes of the types that they are read for.

#![dialect(Rust)]

trait Marked {}

impl Marked for &u8 {}

impl<A: Marked, B: Marked> Marked for (A, B) {}

trait Has {
    type Part: Marked;

    fn get(&self) -> Self::Part;
}

struct Holds<'a, 'b>(&'a u8, &'b u8);

impl<'a, 'b> Has for Holds<'a, 'b> {
    type Part = ((&'a u8, &'b u8), (&'b u8, &'a u8));

    fn get(&self) -> Self::Part {
        ((self.0, self.1), (self.1, self.0))
    }
}

fn first<'a>(a: &'a u8, b: &u8) -> &'a u8 {
    Holds(a, b).get().0.0
}

fn hidden<'a, 'b>(a: &'a u8, b: &'b u8) -> impl Marked + use<'a, 'b> {
    (((a, b), (b, a)), ((a, a), (b, b)))
}

fn main() -> u8 {
    let _ = hidden(&0, &1);
    *first(&0, &1)
}
