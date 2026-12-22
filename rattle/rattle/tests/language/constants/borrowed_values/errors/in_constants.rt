// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use core::cell::Cell;
use private::{Crossing, Section, Signal};

const LEVEL: &Crossing = &Crossing::new();
const VARIABLE: &Section<Cell<u8>, u8> = &Section::new(Signal::caution(Cell::new(5)), 10);

struct Loud(u8);

impl Drop for Loud {
    fn drop(&mut self) {}
}

const ONLY_READ: u8 = (&Loud(1)).0;
const LEFT_BEHIND: &u8 = (&Loud(1), &2).1;
const REPEATED: [&Loud; 0] = [&Loud(1); 0];
