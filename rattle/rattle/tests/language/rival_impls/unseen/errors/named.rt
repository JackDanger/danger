// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A named impl can meet the bound that keeps two impls apart.

#![dialect(Rust)]

use second::{Firing, Kiln};
use std::collections::{LinkedList, VecDeque};
use std::marker::PhantomData;

impl Firing for VecDeque<u16> as Replayed {
    type Heat = u16;

    fn peak(&self) -> u16 {
        self.front().copied().unwrap_or(0)
    }
}

fn refire(kiln: &mut Kiln<Replayed>, readings: VecDeque<u16>) {
    *kiln <<= readings;
}

trait Lens {
    type Image;
}

struct Mount<L: Lens>(PhantomData<L::Image>);

trait Focuses<Through> {}

impl<L: Lens> Focuses<LinkedList<L::Image>> for Mount<L> {}

impl<L: Lens> Focuses<L> for Mount<L> {}

impl Lens for LinkedList<bool> as Pinhole {
    type Image = bool;
}

trait Spring {
    type Coil;
}

struct Latch<S: Spring, Held> {
    coil: S::Coil,
    held: Held,
}

unsafe trait Tensioned {}

unsafe impl<S: Spring> Tensioned for Latch<S, S> {}

unsafe impl<S: Spring> Tensioned for Latch<S, [S::Coil; 4]> {}

struct Tap<T>(Option<T>);

impl Iterator for Tap<i16> as Dripping {
    type Item = i16;

    fn next(&mut self) -> Option<i16> {
        self.0.take()
    }
}

enum Basin<I: IntoIterator> {
    Dry,
    Wet(I::Item),
}

impl<I: IntoIterator> From<I> for Basin<I> {
    fn from(flow: I) -> Basin<I> {
        flow.into_iter().next().map_or(Basin::Dry, Basin::Wet)
    }
}

impl<I: IntoIterator> From<Tap<I::Item>> for Basin<I> {
    fn from(tap: Tap<I::Item>) -> Basin<I> {
        tap.0.map_or(Basin::Dry, Basin::Wet)
    }
}

fn main() {}
