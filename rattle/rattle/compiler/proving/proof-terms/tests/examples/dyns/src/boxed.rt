// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `dyn` whose traits have no clauses leaves no goal.

pub trait Named: Drop {
    fn name(&self) -> &u8;
}

pub trait Shape: Named {
    fn scale(&mut self, by: u8);

    fn area(&self) -> u8 {
        1
    }
}

#[derive(Drop)]
pub struct Dot(u8);

impl Named for Dot {
    fn name(&self) -> &u8 {
        &self.0
    }
}

impl Shape for Dot {
    fn scale(&mut self, by: u8) {
        self.0 ^= by;
    }
}

#[derive(Drop)]
pub struct Canvas {
    top: Option<Box<dyn Shape>>,
}

impl Canvas {
    pub fn add<S: Shape + 'static>(&mut self, shape: S) {
        self.put(Box::new(shape));
    }

    pub fn put(&mut self, mut shape: Box<dyn Shape>) {
        shape.scale(2);
        self.top = Some(shape);
    }
}

pub fn measure(shape: &dyn Shape) -> u8 {
    shape.area() ^ *shape.name()
}

pub fn grow(shape: &mut dyn Shape) {
    while shape.area() < *shape.name() {
        shape.scale(2);
    }
}

pub fn draw() -> u8 {
    let mut canvas = Canvas { top: None };
    canvas.add(Dot(3));
    match &canvas.top {
        Some(shape) => measure(&**shape),
        None => measure(&Dot(0)),
    }
}

pub fn above<'a>(limit: &'a u8) -> Box<dyn FnMut(&u8) -> bool + Drop + Unconditional + 'a> {
    Box::new(move |byte: &u8| *byte > *limit)
}

pub fn is_above(byte: u8, limit: u8) -> bool {
    let mut test = above(&limit);
    test(&byte)
}

/// These hold for every contract of `any`, which the `Unconditional` one doesn't share.
pub fn call_second(any: &dyn Fn(u8), second: &(dyn Fn(u8) + Unconditional)) {
    second(1)
}

pub fn instead_of(any: &dyn Fn(u8)) -> Box<dyn Fn(u8) + Drop + Unconditional> {
    Box::new(|_: u8| {})
}

pub fn call_result(any: &dyn Fn(u8)) {
    let result = instead_of(any);
    result(1);
    call_second(any, &|_: u8| {})
}

pub fn call_any(any: &dyn Fn(u8) -> u8) -> u8
    requires { dyn-Fn.pre any.now 1 }
    ensures { dyn-Fn.post any.now 1 result }
{
    any(1)
}

pub fn call_any_boxed(any: &Box<dyn Fn(u8) -> u8 + Drop>) -> u8
    requires { (it : _) → dyn-Fn.pre it 1 }
{
    any(1)
}

async fn boxes_later() -> Box<dyn Drop> {
    Box::new(1u8)
}

/// `S`'s hidden lifetime is `'static`, as the `dyn`'s is.
pub fn add_to<S: Shape + 'static>(all: &mut Vec<Box<dyn Shape>>, shape: S) {
    all.push(Box::new(shape));
}

pub struct Stencil<'a> {
    shape: Box<dyn Shape>,
    ink: &'a [u8],
    uses: u8,
}

/// Its goal doesn't have the slice's layout.
pub fn uses(stencil: &mut Stencil<'_>) -> u8 {
    stencil.uses
}
