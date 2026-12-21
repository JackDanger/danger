// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `&dyn` in a static and in a constant, and pointers to a generic function in a static.

#![dialect(Rust)]

trait Sides {
    fn sides(&self) -> u8;
}

trait Named {
    fn name(&self) -> &'static str;
}

struct Triangle;

struct Polygon(u8);

struct Twice<T>(T);

impl Sides for Triangle {
    fn sides(&self) -> u8 {
        3
    }
}

impl Sides for Polygon {
    fn sides(&self) -> u8 {
        self.0
    }
}

impl<T: Sides> Sides for Twice<T> {
    fn sides(&self) -> u8 {
        self.0.sides().wrapping_mul(2)
    }
}

impl Named for Polygon {
    fn name(&self) -> &'static str {
        "gon"
    }
}

static SQUARE: Polygon = Polygon(4);

static ALL: [&(dyn Sides + Sync); 3] = [&Triangle, &SQUARE, &Twice(Triangle)];

static BOTH: &(dyn Sides + Named + Sync) = &SQUARE;

const FIRST: &dyn Sides = &Polygon(1);

trait Keep<'a> {
    fn keep(&self, it: &'a u8) -> &'a u8;
}

impl<'a> Keep<'a> for Triangle {
    fn keep(&self, it: &'a u8) -> &'a u8 {
        it
    }
}

static KEEPER: &(dyn for<'a> Keep<'a> + Sync) = &Triangle;

fn widen<T: Copy + Into<u16>>(value: T) -> u16 {
    value.into()
}

fn sides_of<T: Sides>(shape: &T) -> u8 {
    shape.sides()
}

static WIDEN: fn(u8) -> u16 = widen::<u8>;

static COUNT: fn(&Polygon) -> u8 = sides_of::<Polygon>;

impl<T> Sides for [T; 2] {
    fn sides(&self) -> u8 {
        2
    }
}

static LINE: &(dyn Sides + Sync) = &[4u8, 5];

fn first<T: Default>() -> T {
    T::default()
}

static ORIGIN: fn() -> [u16; 3] = first::<[u16; 3]>;

fn at_arrays() -> (u8, [u16; 3]) {
    (LINE.sides(), ORIGIN())
}

fn count_shown(all: &[&dyn std::fmt::Display]) -> usize {
    all.len()
}

/// The array is promoted to a static, and each of these types is dropped as a `Copy` one.
fn of_literals() -> usize {
    count_shown(&[&1, &true, &"text"])
}

fn main() -> u8 {
    let mut total = FIRST.sides().wrapping_add(COUNT(&SQUARE));
    let widened = WIDEN(5) as u8;
    total = total.wrapping_add(*KEEPER.keep(&widened));
    for shape in &ALL {
        total = total.wrapping_add(shape.sides());
    }
    total
        .wrapping_add(BOTH.sides())
        .wrapping_add(BOTH.name().len() as u8)
}
