// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Constants and statics that have the names of variants.

pub const E: u8 = 2;
const N: u8 = 7;
static END: u8 = 9;

#[derive(Clone, Debug, Drop, PartialEq)]
pub enum Dir {
    E,
    N(u8),
    W,
}

#[derive(Drop)]
pub enum Route {
    END,
    Step(Option<Box<Route>>),
}

pub fn east() -> (Dir, u8)
    ensures { result ≡ (types.E, types.E-Constant) }
{
    (Dir::E, E)
}

pub fn cost(dir: Dir) -> u8
    ensures { result ≡ specs.cost dir }
{
    match dir {
        Dir::E => 0,
        Dir::N(steps) => steps,
        Dir::W => N,
    }
}

pub fn empty() -> Route
    ensures variant { result ≡ types.Route.END }
    ensures value { types.END-Constant ≡ 9 }
{
    Route::END
}
