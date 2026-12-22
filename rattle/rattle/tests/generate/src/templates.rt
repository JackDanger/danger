// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The text of a generated program. `$N` stands for a small number, and `$OTHER` for another module.

pub const ROOT: &str = "\
pub trait Measure {
    fn size(&self) -> u32;
    fn shift(&mut self, amount: u32);
}

#[derive(Clone, Copy)]
pub enum Error {
    Empty,
    TooLarge(u32),
}

pub fn mix(left: u32, right: u32) -> u32 {
    (left * 31 + right * 17 + 7) % 1000
}
";

pub const MODULE: &str = "\
use crate::$OTHER;
use crate::{Error, Measure, mix};

#[derive(Clone, Copy)]
pub struct Point {
    pub x: u32,
    pub y: u32,
}

impl Measure for Point {
    fn size(&self) -> u32 {
        mix(self.x, self.y)
    }

    fn shift(&mut self, amount: u32) {
        self.x = mix(self.x, amount);
    }
}

#[derive(Drop)]
pub enum Shape {
    Empty,
    Circle(Point, u32),
    Line { from: Point, to: Point },
    Framed(Box<Shape>),
}

impl Shape {
    pub fn new(seed: u32) -> Shape {
        let center = Point { x: seed, y: $N };
        match seed % 4 {
            0 => Shape::Empty,
            1 => Shape::Circle(center, seed / 2),
            2 => Shape::Line { from: center, to: Point { x: $N, y: seed } },
            _ => Shape::Framed(Box::new(Shape::new(seed / 4))),
        }
    }
}

impl Measure for Shape {
    fn size(&self) -> u32 {
        match self {
            Shape::Empty => 0,
            Shape::Circle(center, radius) => mix(center.size(), *radius),
            Shape::Line { from, to } => larger(from, to).size(),
            Shape::Framed(inner) => mix(inner.size(), $N),
        }
    }

    fn shift(&mut self, amount: u32) {
        match self {
            Shape::Empty => {}
            Shape::Circle(center, _) => center.shift(amount),
            Shape::Line { from, to } => {
                from.shift(amount);
                to.shift(amount);
            }
            Shape::Framed(inner) => inner.shift(amount),
        }
    }
}

#[derive(Drop)]
pub struct Pair<A, B> {
    pub first: A,
    pub second: B,
}

impl<A, B> Pair<A, B> {
    pub fn swapped(self) -> Pair<B, A> {
        let Pair { first, second } = self;
        Pair { first: second, second: first }
    }
}

impl<A: Measure, B: Measure> Measure for Pair<A, B> {
    fn size(&self) -> u32 {
        mix(self.first.size(), self.second.size())
    }

    fn shift(&mut self, amount: u32) {
        self.first.shift(amount);
        self.second.shift(amount);
    }
}

#[derive(Drop)]
struct Link<T> {
    value: T,
    next: Option<Box<Link<T>>>,
}

/// A singly linked list, which grows at the front.
#[derive(Drop)]
pub struct Stack<T> {
    head: Option<Box<Link<T>>>,
}

impl<T: Drop> Stack<T> {
    pub fn new() -> Stack<T> {
        Stack { head: None }
    }

    pub fn push(&mut self, value: T) {
        let next = core::mem::replace(&mut self.head, None);
        self.head = Some(Box::new(Link { value, next }));
    }

    pub fn pop(&mut self) -> Option<T> {
        let boxed = core::mem::replace(&mut self.head, None)?;
        let Link { value, next } = Box::into_inner(boxed);
        self.head = next;
        Some(value)
    }

    pub fn top_mut(&mut self) -> Option<&mut T> {
        match &mut self.head {
            Some(link) => Some(&mut link.value),
            None => None,
        }
    }

    /// Combines the values, from the top down.
    pub fn fold<F: Fn(u32, &T) -> u32 + Drop>(&self, start: u32, step: F) -> u32 {
        let mut result = start;
        let mut rest = &self.head;
        while let Some(link) = rest {
            result = step(result, &link.value);
            rest = &link.next;
        }
        result
    }

    /// Converts each value, which also reverses them.
    pub fn map<U: Drop, F: FnMut(T) -> U + Drop>(mut self, mut convert: F) -> Stack<U> {
        let mut converted = Stack::new();
        while let Some(value) = self.pop() {
            converted.push(convert(value));
        }
        converted
    }
}

impl<T: Measure + Drop> Measure for Stack<T> {
    fn size(&self) -> u32 {
        self.fold($N, |total, value| mix(total, value.size()))
    }

    fn shift(&mut self, amount: u32) {
        if let Some(top) = self.top_mut() {
            top.shift(amount);
        }
    }
}

pub fn larger<'a, T: Measure>(left: &'a T, right: &'a T) -> &'a T {
    if left.size() < right.size() { right } else { left }
}

/// The pair's layout and its impl depend on the parameter, so they are built at run time.
pub fn labeled<T: Measure + Drop>(value: T, label: u32) -> u32 {
    let mut stack = $OTHER::Stack::new();
    stack.push(Pair { first: value, second: Point { x: label, y: $N } });
    stack.shift(label);
    stack.size()
}

pub fn checked<T: Measure>(value: &T, limit: u32) -> Result<u32, Error> {
    let size = value.size();
    if size > limit {
        return Err(Error::TooLarge(size - limit));
    }
    if size == 0 { Err(Error::Empty) } else { Ok(size) }
}

fn checked_sum<A: Measure, B: Measure>(pair: &Pair<A, B>) -> Result<u32, Error> {
    let first = checked(&pair.first, 900)?;
    let second = $OTHER::checked(&pair.second, 900)?;
    Ok(mix(first, second))
}

fn size_of_any(value: &dyn Measure) -> u32 {
    mix(value.size(), $N)
}
";

/// Each may read `seed` and `total`, and keeps `total` below 1,000.
pub const STATEMENTS: [&str; 11] = [
    "
    total = (total * $N + $N) % 1000;
",
    "
    if total > 100 + $N {
        total -= $N;
    } else {
        total = mix(total >> 1, seed ^ $N);
    }
",
    "
    // Keep the total in range before the next step.
    let mut count = 0;
    while count < 3 {
        total = (total + count * $N) % 1000;
        count += 1;
    }
",
    "
    let mut shape = Shape::new(total);
    shape.shift($N);
    total = mix(total, shape.size());
",
    "
    let near = Point { x: total, y: $N };
    let far = Point { x: $N, y: seed };
    total = $OTHER::larger(&near, &far).size();
",
    "
    let mut stack = Stack::new();
    stack.push($OTHER::Shape::new(total));
    stack.push($OTHER::Shape::new(seed));
    stack.shift($N);
    total = mix(total, stack.size());
",
    "
    let mut numbers = $OTHER::Stack::new();
    numbers.push(total);
    numbers.push($N);
    let mut calls = 0;
    let points = numbers.map(|x| {
        calls += 1;
        Point { x, y: calls }
    });
    total = points.fold(calls, |sum, point| mix(sum, point.x));
",
    "
    let pair = Pair { first: Shape::new(seed), second: Point { x: total, y: $N } };
    total = match checked_sum(&pair.swapped()) {
        Ok(sum) => sum,
        Err(Error::TooLarge(excess)) => mix(total, excess),
        Err(Error::Empty) => mix(total, $N),
    };
",
    "
    total = $OTHER::labeled(Shape::new(total), seed);
",
    "
    // The callee sees only a table of methods.
    let point = $OTHER::Point { x: seed, y: total };
    total = size_of_any(&point);
",
    "
    let (low, high) = if total < seed { (total, seed) } else { (seed, total) };
    total = mix(high - low, (low & 127) + $N);
",
];
