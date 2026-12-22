// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A constant runs the drops and upcasts that the compiler wrote for other crates.

#![dialect(Rust)]

use builders::{Builder, Label, WEIGHED, Weighed, measurer};
use std::cell::Cell;

const HIDDEN: usize = Label::new("a").len();
const GENERIC: usize = Builder::new((Cell::new(1u8), Label::new(""))).len();
const OF_THE_LIBRARY: usize = (0..=9, 4).1;

const CAPTURED: usize = {
    let _measure = measurer(Label::new(""));
    8
};

static UPCAST: &dyn Weighed = WEIGHED;

fn main() -> u8 {
    (HIDDEN + GENERIC + OF_THE_LIBRARY + CAPTURED + UPCAST.weight()) as u8
}
