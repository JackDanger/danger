// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Another crate's constants and statics.

#![total]

use tables::{DIGITS, Delay, FARTHER, LAST, NAME, Peer, SQUARES, Step, THREE, WORDS};

const STEEPER: Step = Step { slope: 2 * FARTHER.slope, ..FARTHER };
static NAMES: [&str; 1] = [NAME];

const TIMEOUT: Delay = Delay::from_millis(2500);
const DELAYS: [Delay; 2] = [Delay::ZERO, TIMEOUT];
static PEER: Peer<char> = Peer::local(80, 'x');

fn timeout() -> u64
    ensures { result ≡ 2 }
{
    DELAYS[1].seconds()
}

fn peer() -> &'static Peer<char> {
    &PEER
}

fn slopes() -> bool
    ensures { result ≡ true }
{
    STEEPER.slope < LAST.slope
}

fn lengths() -> usize
    ensures { result ≡ 12 }
{
    NAMES[0].len() + WORDS[0].0.len()
}

fn main() -> u8
    ensures { result ≡ 30 }
{
    timeout();
    peer();
    slopes();
    lengths();
    FARTHER.length + SQUARES[4] + THREE.value + DIGITS[1].value
}
