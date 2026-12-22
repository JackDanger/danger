// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Signals and track, whose parts only this crate can name.

#![dialect(Rust)]

use core::cell::Cell;
use core::marker::PhantomData;

pub trait Speed {
    fn limit(&self) -> u8;
}

impl Speed for u8 {
    fn limit(&self) -> u8 {
        *self
    }
}

enum Aspect<S> {
    Stop,
    Caution(S),
    Clear,
}

pub struct Signal<S>(Aspect<S>);

impl<S> Signal<S> {
    pub const fn stop() -> Self {
        Signal(Aspect::Stop)
    }

    pub const fn caution(speed: S) -> Self {
        Signal(Aspect::Caution(speed))
    }

    pub const fn clear() -> Self {
        Signal(Aspect::Clear)
    }
}

impl<S: Speed> Signal<S> {
    /// How fast a train may pass it, on a line that allows `line`.
    pub fn passing_speed(&self, line: u8) -> u8 {
        match &self.0 {
            Aspect::Stop => 0,
            Aspect::Caution(speed) => speed.limit().min(line),
            Aspect::Clear => line,
        }
    }
}

/// The track between two signals. It names its traffic, and holds none.
pub struct Section<S, Traffic> {
    ends: [Signal<S>; 2],
    line: u8,
    traffic: PhantomData<Traffic>,
}

impl<S, Traffic> Section<S, Traffic> {
    pub const fn new(entry: Signal<S>, line: u8) -> Self {
        Section {
            ends: [entry, Signal::clear()],
            line,
            traffic: PhantomData,
        }
    }
}

impl<S: Speed, Traffic> Section<S, Traffic> {
    /// How much speed a train has to lose before it enters.
    pub fn braking(&self) -> u8 {
        self.line - self.ends[0].passing_speed(self.line)
    }
}

/// The cars that stand on each track.
pub struct Yard<const TRACKS: usize>([u8; TRACKS]);

impl<const TRACKS: usize> Yard<TRACKS> {
    pub const fn new(cars: [u8; TRACKS]) -> Self {
        Yard(cars)
    }

    pub fn cars(&self) -> u8 {
        let mut total = 0;
        for standing in &self.0 {
            total += standing;
        }
        total
    }
}

struct Treadle {
    axles: Cell<u8>,
}

pub struct Crossing {
    treadle: Treadle,
}

impl Crossing {
    pub const fn new() -> Self {
        Crossing {
            treadle: Treadle {
                axles: Cell::new(0),
            },
        }
    }

    /// Counts one more axle, and says how many have passed.
    pub fn count_axle(&self) -> u8 {
        let axles = self.treadle.axles.get() + 1;
        self.treadle.axles.set(axles);
        axles
    }
}
