// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `drop` with no body, where a parameter's bound has an associated type.

use std::str::FromStr;

trait Plant {
    type Seed;

    fn sprouts(seed: &Self::Seed) -> bool;
}

/// It is linear, so only a borrow can mention it in a type that drops.
struct Radish;

impl Plant for Radish {
    type Seed = u8;

    fn sprouts(seed: &u8) -> bool {
        *seed > 4
    }
}

struct Cloche<'a, P: Plant> {
    covers: &'a Option<P>,
}

impl<P: Plant> Drop for Cloche<'_, P> {
    fn drop(&mut self);
}

fn shelters_a_sprout<P: Plant>(cloche: Cloche<'_, P>, seed: &P::Seed) -> bool {
    cloche.covers.is_some() && P::sprouts(seed)
}

struct Marker<T: FromStr + Drop> {
    reading: T,
}

impl<T: FromStr + Drop> Drop for Marker<T> {
    fn drop(&mut self);
}

#[derive(Drop)]
enum Bed<T: FromStr + Drop> {
    Bare,
    Marked(Marker<T>),
}

fn is_marked<T: FromStr + Drop>(bed: Bed<T>) -> bool {
    match &bed {
        Bed::Bare => false,
        Bed::Marked(_) => true,
    }
}

fn main() -> u8 {
    let pot = Some(Radish);
    let sheltered = shelters_a_sprout(Cloche { covers: &pot }, &6);
    let pulled = match pot {
        Some(Radish) => true,
        None => false,
    };
    let stake = Marker { reading: 'r' };
    let named = Bed::Marked(Marker {
        reading: String::from("beans"),
    });
    if sheltered
        && pulled
        && stake.reading == 'r'
        && is_marked(named)
        && !is_marked(Bed::<u16>::Bare)
    {
        0
    } else {
        1
    }
}
