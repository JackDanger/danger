// Copyright 2009-2021 Intel Corporation
// SPDX-License-Identifier: Apache-2.0
// Modified by Anthropic, 2026-12-14

//! The reference tries one ray against one box or one ball.

use crate::number::Number;
use crate::words::{Hits, get};
use crate::{DEAD, END, LANES, Walker};
use core::hint::select_unpredictable as pick;

ghost { from Rattle.kernel.specs.Reference use Lists, Tries, after_ball, hit, is_met, key, shape };
ghost { from Rattle.kernel.specs.Steps use LANES, count, ray_of, words };
ghost { use Rattle.kernel.specs.Tests as spec };
ghost { from native.Bool use eqb };

const GRAZE: u32 = 0x2f94_6f1f;

/// Gives a frame's keys, and whether any is live.
#[inline(always)]
pub fn try_boxes(w: &Walker, rows: &[[f32; LANES]; 6]) -> ([u32; LANES], bool)
    ensures keys { Lists LANES result.0 (key rows.now (words w.now)) }
    ensures any { result.1 ≡ not (eqb (count (is_met rows.now (words w.now))) 0) }
{
    let (mut keys, mut any) = ([DEAD; LANES], false);
    for lane in 0..LANES {
        let (met, time) = try_box(w, rows, lane, get(w, END));
        keys[lane] = pick(met, time, DEAD);
        any |= met;
    }
    (keys, any)
}

/// Says whether the ray meets it before `end`, and gives the bits of that time.
#[inline(always)]
fn try_box(w: &Walker, rows: &[[f32; LANES]; 6], lane: usize, end: u32) -> (bool, u32)
    requires { lane < LANES }
    ensures { Tries spec.meets_box spec.box_time w.now (shape rows.now lane) end result }
{
    let (a, b) = (crossing(w, rows, lane, 0, 0), crossing(w, rows, lane, 0, 3));
    let (c, d) = (crossing(w, rows, lane, 1, 1), crossing(w, rows, lane, 1, 4));
    let (e, f) = (crossing(w, rows, lane, 2, 2), crossing(w, rows, lane, 2, 5));
    let time = a.min(b).max(c.min(d).max(e.min(f))).max(Number::new(0.0));
    let exit = a.max(b).min(c.max(d).min(e.max(f)));
    (time.below(exit.min(Number::from_bits(end))), time.to_bits())
}

#[inline(always)]
fn crossing(w: &Walker, rows: &[[f32; LANES]; 6], lane: usize, axis: usize, face: usize) -> Number
    requires { lane < LANES × axis < 3 × face < 6 }
    ensures { result ≡ spec.crossing (ray_of (words w.now)) (shape rows.now lane) axis face }
{
    ray(w, axis).mul_sub(cell(rows, lane, face), ray(w, 3 + axis))
}

#[inline(always)]
pub fn try_balls(w: &Walker, rows: &[[f32; LANES]; 4], row: usize, before: Hits) -> Hits
    ensures {
        (lane : ℕ) → lane < LANES
        → hit result lane ≡ after_ball rows.now (words w.now) lane row (hit before lane)
    }
{
    let (mut ends, mut flags) = ([0; LANES], [0; LANES]);
    for lane in 0..LANES {
        let end = before.ends[lane];
        let (met, time) = try_ball(w, rows, lane, end);
        ends[lane] = pick(met, time, end);
        flags[lane] = met as u32;
    }
    // As one loop, the two wouldn't be vectorized.
    let (mut causes, first) = (
        [0; LANES],
        (2 * LANES * (row % (0x8000_0000 / LANES))) as u32,
    );
    for i in 0..LANES {
        causes[i] = pick(flags[i] == 1, first + 2 * i as u32, before.causes[i]);
    }
    Hits { ends, causes }
}

#[inline(always)]
fn try_ball(w: &Walker, rows: &[[f32; LANES]; 4], lane: usize, end: u32) -> (bool, u32)
    requires { lane < LANES }
    ensures { Tries spec.meets_ball spec.ball_time w.now (shape rows.now lane) end result }
{
    let (middle, square) = approach(w, rows, lane);
    let is_deep = Number::from_bits(GRAZE).below(square);
    let half = square.sqrt();
    let time = (middle - half).max(Number::new(0.0));
    (
        is_deep & time.below((middle + half).min(Number::from_bits(end))),
        time.to_bits(),
    )
}

#[inline(always)]
fn approach(w: &Walker, rows: &[[f32; LANES]; 4], lane: usize) -> (Number, Number)
    requires { lane < LANES }
    ensures middle { result.0 ≡ spec.middle (ray_of (words w.now)) (shape rows.now lane) }
    ensures square { result.1 ≡ spec.square (ray_of (words w.now)) (shape rows.now lane) }
{
    let (x, dx) = (cell(rows, lane, 0) - ray(w, 6), ray(w, 9));
    let (y, dy) = (cell(rows, lane, 1) - ray(w, 7), ray(w, 10));
    let (z, dz) = (cell(rows, lane, 2) - ray(w, 8), ray(w, 11));
    let middle = z.mul_add(dz, y.mul_add(dy, x * dx));
    let (x, y, z) = (
        dx.mul_sub(middle, x),
        dy.mul_sub(middle, y),
        dz.mul_sub(middle, z),
    );
    let radius = cell(rows, lane, 3);
    (
        middle,
        (radius * radius)
            .less_square(x)
            .less_square(y)
            .less_square(z),
    )
}

#[inline(always)]
fn ray(w: &Walker, index: usize) -> Number
    requires { index < 12 }
    ensures { result ≡ ray_of (words w.now) index }
{
    Number::from_bits(get(w, index))
}

#[inline(always)]
fn cell<const N: usize>(rows: &[[f32; LANES]; N], lane: usize, row: usize) -> Number
    requires { lane < LANES × row < N }
    ensures { result ≡ shape rows.now lane row }
{
    Number::new(rows[row][lane])
}
