// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Generic code reaches the bit operators through its bounds alone, on values and on references.

#![dialect(Rust)]

use std::fmt::Display;
use std::mem::size_of_val;
use std::ops::{BitAnd, BitOr, BitXor, BitXorAssign, Not, Shl, ShlAssign, Shr};

/// A row of lamps, one for each bit.
trait Marquee: Sized
    + Display
    + Shl<u8, Output = Self>
    + ShlAssign<u8>
    + Shr<u8, Output = Self>
    + for<'a> BitAnd<&'a Self, Output = Self>
    + for<'a> BitXorAssign<&'a Self> {}

impl Marquee for u8 {}

impl Marquee for i64 {}

impl Marquee for u128 {}

enum Cue<'a, M> {
    Climb(u8),
    Leap(u8),
    Sink(u8),
    Only(&'a M),
    Flip(&'a M),
}

fn play<M: Marquee>(mut lit: M, cues: &[Cue<M>]) {
    print!("{lit}");
    for cue in cues {
        match *cue {
            Cue::Climb(places) => lit <<= places,
            Cue::Leap(places) => lit = lit << places,
            Cue::Sink(places) => lit = lit >> places,
            Cue::Only(lamps) => lit = lit & lamps,
            Cue::Flip(lamps) => lit ^= lamps,
        }
        print!(", {lit}");
    }
    println!();
}

/// A switch changes its lamp, a blown lamp stays dark, and one on a battery shines anyway.
fn shining<L>(lit: &L, switched: &L, blown: &L, on_battery: &L) -> L
where
    for<'a> &'a L: BitXor<&'a L, Output = L>
        + BitAnd<L, Output = L>
        + BitOr<&'a L, Output = L>
        + Not<Output = L>,
{
    let wanted = lit ^ switched;
    let working = &wanted & !blown;
    &working | on_battery
}

fn main() {
    use Cue::{Climb, Flip, Leap, Only, Sink};

    play(
        0b1011_0110u8,
        &[
            Climb(2),
            Flip(&0b0101_0101),
            Sink(2),
            Only(&0b1111_0001),
            Leap(3),
        ],
    );
    play(
        -1000i64,
        &[
            Sink(4),
            Climb(60),
            Flip(&-1),
            Sink(58),
            Only(&0b0111_1110),
            Leap(57),
        ],
    );
    play(
        9u128,
        &[
            Climb(124),
            Flip(&u128::MAX),
            Sink(60),
            Only(&(5 << 64 | 6)),
            Leap(62),
        ],
    );

    println!("{:x}", shining::<u16>(&0xf0f0, &0x3c3c, &0x0ff0, &0x0101));
    println!("{}", shining::<i8>(&-86, &15, &36, &6));
    let both = [false, true];
    for lit in &both {
        for switched in &both {
            for blown in &both {
                for on_battery in &both {
                    let shines = shining::<bool>(lit, switched, blown, on_battery);
                    print!("{}", if shines { '*' } else { '.' });
                }
            }
            print!("|");
        }
    }
    println!();

    let climbed = Shl::shl(0x6000_0001, 2u8);
    println!("{climbed} in {} bytes", size_of_val(&climbed));
    let with_ends = BitOr::bitor(&0x0ff0, 0x8001);
    println!("{with_ends} in {} bytes", size_of_val(&with_ends));
}
