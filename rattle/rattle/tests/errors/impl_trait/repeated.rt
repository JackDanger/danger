// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A returned `impl Trait` has one impl of each trait, so it can't promise one at two lifetimes.

trait Lend<'a> {
    fn get(&self) -> &'a u8;
}

trait Forever: Lend<'static> {}

trait Give<T> {
    fn give(&self) -> T;
}

trait GivesForever: Give<&'static u8> {}

trait Holds {
    type Held;
}

trait HoldsForever: Holds<Held = &'static u8> {}

#[derive(Clone, Copy)]
struct Short<'x, T>(&'x u8, T);

#[derive(Clone, Copy)]
struct Wrapper<T>(T);

impl<'a, T: Lend<'a>> Lend<'a> for Wrapper<T> {
    fn get(&self) -> &'a u8 {
        self.0.get()
    }
}

impl<T: Forever> Forever for Wrapper<T> {}

fn by_clause<'x>(it: Short<'x, u8>) -> impl Lend<'x> + Forever + Copy
where
    Short<'x, u8>: Lend<'x> + Forever,
{
    it
}

fn generic<'x, T: Copy>(it: Short<'x, T>) -> impl Lend<'x> + Forever + Copy
where
    Short<'x, T>: Lend<'x> + Forever,
{
    it
}

fn in_types<'x>(it: Short<'x, u8>) -> impl Give<&'x u8> + GivesForever + Copy
where
    Short<'x, u8>: Give<&'x u8> + GivesForever,
{
    it
}

fn wrapped<'x>(it: Short<'x, u8>) -> impl Lend<'x> + Forever + Copy
where
    Short<'x, u8>: Lend<'x> + Forever,
{
    Wrapper(it)
}

fn written_twice<'x, T: Lend<'x> + Copy>(it: T) -> impl Lend<'x> + Lend<'static> + Copy {
    it
}

fn for_all<'x, T: Lend<'x> + Copy>(it: T) -> impl Lend<'x> + for<'a> Lend<'a> + Copy {
    it
}

fn in_binding<'x, T>(it: T) -> impl Holds<Held = &'x u8> + HoldsForever + Copy
where
    T: Holds<Held = &'x u8> + HoldsForever + Copy,
{
    it
}

fn same<'x, T: Forever + Copy>(it: T) -> impl Lend<'static> + Forever + Copy {
    it
}

trait First<'a>: Lend<'a> {}

trait Second<'a, 'b>: Lend<'b> {}

fn renamed<T>(it: T) -> impl for<'a> First<'a> + for<'a, 'b> Second<'a, 'b> + Copy
where
    T: for<'a> First<'a> + for<'a, 'b> Second<'a, 'b> + Copy,
{
    it
}

fn main() {}
