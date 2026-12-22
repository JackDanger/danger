// pbrt is Copyright(c) 1998-2020 Matt Pharr, Wenzel Jakob, and Greg Humphreys.
// The pbrt source code is licensed under the Apache License, Version 2.0.
// SPDX: Apache-2.0
// Modified by Anthropic, 2026-12-14

//! The numbers that steer a path. All pixels share the pattern, so it is a table.

use crate::PACKETS;
use crate::net::thrown;
use core::f32::consts::TAU;
use lanes::{Floats, Vectors};

ghost {
  from Rattle.fast.specs.Dice use
    Counts, Filled, IsDie, IsPacket, IsRow, IsSphere, IsTurn, Points, Shows, shift
};
ghost { from Rattle.fast.specs.Net use faces };

type Noise = [u16; 16];

/// A die's 16 bits pick a step, and it stands for that step's middle. So we count in half steps.
const HALF_STEP: f32 = 0.5 / 65536.0;

#[derive(Drop)]
pub struct Dice {
    table: [[Turns; PACKETS]; 16],
    ghost is_right: { Filled 16 table IsRow },
}

/// Parts of a full turn, with their cosines and sines.
#[derive(Clone, Copy)]
pub struct Turns {
    pub part: Floats,
    pub cos: Floats,
    pub sin: Floats,
}

/// One of a pixel's dice, for all of its throws.
#[derive(Clone, Copy)]
pub struct Die<'a> {
    pub throws: &'a [Turns; PACKETS],
    pub shift: Floats,
}

/// Two of them, which pick a point on the unit sphere.
#[derive(Clone, Copy)]
pub struct Sphere<'a> {
    pub depth: Die<'a>,
    pub throws: &'a [Turns; PACKETS],
    pub shift: Turns,
}

impl Dice {
    pub fn new() -> Dice {
        let mut table = [[Turns::all(0); PACKETS]; 16];
        for die in 0..16 {
            table[die] = Turns::row(die);
        }
        Dice { table }
    }

    pub fn die(&self, noise: &[Noise], pixel: u32, i: usize) -> Die<'_>
        requires { i < 16 }
        ensures { IsDie result (faces noise.now pixel i) }
    {
        Die {
            throws: &self.table[i],
            shift: part(shift(noise, pixel, i)),
        }
    }

    pub fn sphere(&self, noise: &[Noise], pixel: u32, i: usize) -> Sphere<'_>
        requires { i < 15 }
        ensures { IsSphere result (faces noise.now pixel i) (faces noise.now pixel (i + 1)) }
    {
        let shift = Turns::all(shift(noise, pixel, i + 1));
        Sphere {
            depth: self.die(noise, pixel, i),
            throws: &self.table[i + 1],
            shift,
        }
    }
}

impl Die<'_> {
    /// Nothing here rounds, since a float has 24 bits and these numbers need 18.
    #[inline(always)]
    pub fn roll(&self, packet: usize) -> Floats
        requires { packet < 32 }
        ensures { (a : _) → IsDie self.now a → Shows result a packet }
    {
        let (sum, one) = (self.throws[packet].part + self.shift, Floats::all(1.0));
        sum - one.only(one.below(sum))
    }
}

impl Sphere<'_> {
    /// The noise turns all of a pixel's angles alike, so no path needs a sine of its own.
    #[inline(always)]
    pub fn roll(&self, packet: usize) -> Vectors
        requires { packet < 32 }
        ensures { (a b : _) → IsSphere self.now a b → Points result a b packet }
    {
        let (angle, shift) = (self.throws[packet], self.shift);
        let cos = angle.cos * shift.cos - angle.sin * shift.sin;
        let sin = angle.sin * shift.cos + angle.cos * shift.sin;
        let depth = Floats::all(2.0) * self.depth.roll(packet);
        let radius = (depth * (Floats::all(2.0) - depth)).sqrt();
        Vectors {
            x: radius * cos,
            y: radius * sin,
            z: Floats::all(1.0) - depth,
        }
    }
}

impl Turns {
    fn all(halves: u32) -> Turns
        requires { halves < 2 * 65536 }
        ensures { (lane : ℕ) → IsTurn result lane halves }
    {
        let part = part(halves);
        let (sin, cos) = (Floats::all(TAU) * part).get(0).sin_cos();
        Turns {
            part,
            cos: Floats::all(cos),
            sin: Floats::all(sin),
        }
    }

    fn packet(die: usize, packet: usize) -> Turns
        requires { die < 16 × packet < 32 }
        ensures { IsPacket 8 result die packet }
    {
        let mut turns = Turns::all(0);
        for lane in 0..8 {
            let turn = Turns::all(2 * thrown(PACKETS * lane + packet, die));
            turns.part.set(lane, turn.part.get(0));
            turns.cos.set(lane, turn.cos.get(0));
            turns.sin.set(lane, turn.sin.get(0));
        }
        turns
    }

    fn row(die: usize) -> [Turns; PACKETS]
        requires { die < 16 }
        ensures { IsRow result die }
    {
        let mut row = [Turns::all(0); PACKETS];
        for packet in 0..PACKETS {
            row[packet] = Turns::packet(die, packet);
        }
        row
    }
}

fn shift(noise: &[Noise], pixel: u32, i: usize) -> u32
    requires { i < 16 }
    ensures { (result ≡ 2 * shift noise.now pixel i + 1) × result < 2 * 65536 }
{
    if noise.is_empty() {
        1
    } else {
        2 * noise[pixel as usize % noise.len()][i] as u32 + 1
    }
}

fn part(halves: u32) -> Floats
    requires { halves < 2 * 65536 }
    ensures { (lane : ℕ) → Counts (result lane) halves }
{
    Floats::all(halves as f32) * Floats::all(HALF_STEP)
}
