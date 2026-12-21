// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `dyn` or a pointer keeps its code's bounds, and one of those has an associated type that takes a lifetime.

use std::borrow::CowStr;
use std::fmt::{Debug, Display};

trait Run {
    fn run(&self) -> u8;
}

impl Run for &u8 {
    fn run(&self) -> u8 {
        **self
    }
}

trait Lend {
    type Item<'a>: Run + Copy;

    fn lend<'a>(from: &'a u8) -> Self::Item<'a>;
}

struct Plain;

impl Lend for Plain {
    type Item<'a> = &'a u8;

    fn lend<'a>(from: &'a u8) -> &'a u8 {
        from
    }
}

struct Lending<L>(L, u8);

impl<L: Lend> Run for Lending<L> {
    fn run(&self) -> u8 {
        L::lend(&self.1).run()
    }
}

fn as_a_dyn(it: &Lending<Plain>) -> &dyn Run {
    it
}

fn run_once<L: Lend>(from: u8) -> u8 {
    L::lend(&from).run()
}

fn as_a_pointer() -> fn(u8) -> u8 {
    run_once::<Plain>
}

fn shown<'a>(text: &'a CowStr<'a>) -> (&'a dyn Display, &'a dyn Debug) {
    (text, text)
}
