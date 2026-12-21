// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Another crate's impls at its private type count, though nothing here can name that type.

#![dialect(Rust)]

use second::{Stains, Tray};
use std::collections::LinkedList;
use std::ops::Sub;

struct Wall;

struct Broom;

trait Dirty {}

impl<T: Stains<Wall>> Dirty for T {}

impl<T> Dirty for LinkedList<T> {}

trait Sweepable {}

impl<T: Sub<Broom>> Sweepable for T {}

impl<T> Sweepable for Tray<T> {}

impl<T> Sweepable for Box<Tray<T>> {}

fn main() {}
