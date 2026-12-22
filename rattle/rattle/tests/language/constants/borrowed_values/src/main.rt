// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Constants and statics borrow what another crate builds, where its hidden parts can't change or be dropped.

#![dialect(Rust)]

use core::cell::Cell;
use private::{Section, Signal, Speed, Yard};

struct Freight;

struct Board(u8);

impl Speed for Board {
    fn limit(&self) -> u8 {
        self.0
    }
}

trait Route: Speed + Sized + 'static {
    const SIGNALS: &'static [Signal<Self>];
}

impl Route for Board {
    const SIGNALS: &'static [Signal<Self>] = &[
        Signal::caution(Board(4)),
        Signal::stop(),
        Signal::clear(),
    ];
}

static BRANCH: &Section<u8, Freight> = &Section::new(Signal::caution(6), 10);
const DEPOT: &Yard<3> = &Yard::new([2, 1, 4]);
const HOME: Signal<u8> = Signal::caution(3);
const CLOSED: &Section<u8, Cell<u8>> = &Section::new(Signal::stop(), 15);

fn home() -> &'static Signal<u8> {
    const { &HOME }
}

fn speeds<R: Route>(line: u8) -> u8 {
    let mut total = 0;
    for signal in R::SIGNALS {
        total += signal.passing_speed(line);
    }
    total
}

fn main() -> u8 {
    let speeds = speeds::<Board>(9) + home().passing_speed(20);
    speeds + BRANCH.braking() + CLOSED.braking() + DEPOT.cars()
}
