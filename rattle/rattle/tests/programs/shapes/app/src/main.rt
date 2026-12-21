// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use shape::{Maker, Shape, child_sides, last_piece, made_sides, twin_sides};

#[derive(Clone)]
struct Square {
    depth: Box<u8>,
}

impl Shape for Square {
    fn sides(&self) -> u8 {
        4
    }

    fn children(&self) -> Vec<Square> {
        let mut all = Vec::new();
        if *self.depth > 0 {
            let child = Square {
                depth: Box::new(self.depth.wrapping_sub(1)),
            };
            all.push(child.clone());
            all.push(child);
        }
        all
    }

    fn split_off(&mut self) -> Option<Square> {
        *self.depth = self.depth.checked_sub(1)?;
        Some(self.clone())
    }
}

#[derive(Clone)]
struct Triangle;

impl Shape for Triangle {
    fn sides(&self) -> u8 {
        3
    }

    fn children(&self) -> Vec<Triangle> {
        vec![Triangle, Triangle, Triangle, Triangle, Triangle]
    }

    fn split_off(&mut self) -> Option<Triangle> {
        None
    }
}

#[derive(Clone)]
struct Line(Box<bool>);

impl Shape for Line {
    fn sides(&self) -> u8 {
        1
    }

    fn children(&self) -> Vec<Line> {
        Vec::new()
    }

    fn split_off(&mut self) -> Option<Line> {
        None
    }
}

struct Pen;

impl Maker<bool> for Pen {
    type Made = Line;

    fn make(&self, from: bool) -> Line {
        Line(Box::new(from))
    }
}

fn main() -> u8 {
    let (mut square, mut total) = (Square { depth: Box::new(2) }, made_sides(&Pen));
    let shapes: Vec<Box<dyn Shape>> = vec![Box::new(square.clone()), Box::new(Triangle)];
    for shape in &shapes {
        total = total.wrapping_add(twin_sides(&**shape));
        total = total.wrapping_add(child_sides(&**shape));
    }
    total.wrapping_add(last_piece(&mut square, &Triangle))
}
