// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= undecided: a `dyn` may be passed by value

trait Shape { fn area(self) -> u8; }

#[derive(Drop)]
struct Square(u8);

impl Shape for Square { fn area(self) -> u8 { self.0 * self.0 } }

fn main() -> u8 { let it: Box<dyn Shape + Drop> = Box::new(Square(3)); it.area() }
