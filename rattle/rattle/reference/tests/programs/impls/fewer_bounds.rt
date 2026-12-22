// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 21

trait First { fn first(&self) -> u8; }
trait Second { fn second(&self) -> u8; }

impl First for u8 { fn first(&self) -> u8 { 1 } }
impl Second for u8 { fn second(&self) -> u8 { 20 } }

trait Both<T> {
    fn some(&self, it: &T) -> u8 where T: First, T: Second { it.first() + it.second() }
    fn none(&self, it: &T) -> u8 where T: First { it.first() + 100 }
}

impl<T> Both<T> for bool {
    fn some(&self, it: &T) -> u8 where T: Second { it.second() }
    fn none(&self, _it: &T) -> u8 { 1 }
}

fn through<B: Both<u8>>(it: &B) -> u8 { it.some(&0) + it.none(&0) }

fn main() -> u8 { through(&true) }
