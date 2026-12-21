// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A program that is proved to end, though it opens `dyn`s and drops values of their hidden types.

trait Shape: Clone + Drop {
    fn sides(&self) -> u8;

    fn twin(&self) -> Self;

    fn split(&mut self) -> Self;
}

#[derive(Drop)]
#[total]
struct Polygon(u8);

impl Clone for Polygon {
    #[total]
    fn clone(&self) -> Polygon {
        Polygon(self.0)
    }
}

impl Shape for Polygon {
    #[total]
    fn sides(&self) -> u8 {
        self.0
    }

    #[total]
    fn twin(&self) -> Polygon {
        Polygon(self.0)
    }

    #[total]
    fn split(&mut self) -> Polygon {
        self.0 /= 2;
        Polygon(self.0)
    }
}

#[total]
fn sides_of<T: Shape>(shape: T) -> u8 {
    shape.sides()
}

#[total]
fn sides_of_twin(shape: &dyn Shape) -> u8
    requires { CallsEnd this-call shape.now }
{
    sides_of(shape.twin().clone())
}

#[total]
fn halve(shape: &mut dyn Shape)
    requires { CallsEnd this-call shape.old }
{
    shape.split();
}

#[total]
fn main() -> u8 {
    let mut hexagon = Polygon(6);
    halve(&mut hexagon);
    sides_of_twin(&hexagon);
    let shape: &dyn Shape = &hexagon;
    shape.twin().sides()
}
