// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The loops around a position.

ghost { from Rattle.specializer_passes.specs.Scanning use first_start, loop_end };
ghost { from std.List use reverse };

use crate::code::Value;
use crate::table::Table;

#[derive(Drop)]
pub struct Loops {
    /// The start and the end of each.
    all: Table<(u32, u32)>,
    innermost: u32,
    ghost is_last: { innermost ≡ first_start (reverse all) },
}

impl Loops {
    #[never_panics]
    pub fn new() -> Self {
        Loops {
            all: Table::new(),
            innermost: 0,
        }
    }

    #[never_panics]
    pub fn clear(&mut self)
        ensures { self.new.all ≡ [] }
    {
        self.all.clear();
        self.innermost = 0;
    }

    #[never_panics]
    pub fn enter(&mut self, start: u32, end: u32)
        ensures { self.new.all ≡ self.old.all ++ [ (start, end) ] }
    {
        self.all.push((start, end));
        self.innermost = start;
    }

    #[never_panics]
    pub fn leave(&mut self)
        ensures { reverse self.new.all ≡ drop 1 (reverse self.old.all) }
    {
        self.all.pop();
        self.innermost = last_start(&self.all);
    }

    /// Whether some loop starts after the value.
    #[inline(always)]
    #[never_panics]
    pub fn start_after(&self, value: Value) -> bool
        ensures { result ≡ ltb value self.now.innermost }
    {
        value < self.innermost
    }

    /// A value that a loop uses has to last through all of it.
    #[never_panics]
    pub fn end_after(&self, value: Value) -> u32
        requires { value < self.now.innermost }
        ensures { result ≡ loop_end self.now.all value }
    {
        for it in self.all.as_slice() {
            if value < it.0 {
                return it.1;
            }
        }
        unreachable!()
    }
}

/// Outside all loops it is 0, which no value comes before.
#[never_panics]
fn last_start(loops: &Table<(u32, u32)>) -> u32
    ensures { result ≡ first_start (reverse loops.now) }
{
    match loops.as_slice().last() {
        Some(outer) => outer.0,
        None => 0,
    }
}
