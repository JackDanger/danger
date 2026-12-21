// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The reference's work on a walker's words.

use crate::number::Number;
use crate::{LANES, PARTS, Walker};
use core::hint::select_unpredictable as pick;

ghost { from Rattle.kernel.specs.Reference use Lists, hit, joined, live };
ghost {
  from Rattle.kernel.specs.Steps use
    LANES, WORDS, across, count, least, nearest, put, put_lanes, sooner, words
};
ghost { from Rattle.kernel.specs.Tests use float };
ghost { from Rattle.lanes.specs.Lanes use lt };
ghost { from native.Bool use ltb };

/// Where the last eight lanes start.
const LAST: usize = LANES - 8;

/// An end and its cause.
pub type Hit = (u32, u32);

#[derive(Clone, Copy)]
pub struct Hits {
    pub ends: [u32; LANES],
    pub causes: [u32; LANES],
}

#[inline(always)]
pub fn get(w: &Walker, index: usize) -> u32
    requires { index < WORDS }
    ensures { result ≡ words w.now index }
{
    w[index]
}

#[inline(always)]
pub fn put(w: &mut Walker, index: usize, word: u32)
    requires { index < WORDS }
    ensures { words w.new ≡ put index word (words w.old) }
{
    w[index] = word;
}

#[inline(always)]
pub fn get_lanes(w: &Walker, start: usize) -> [u32; LANES]
    requires { start + LANES ≤ WORDS }
    ensures { Lists LANES result λ lane. words w.now (start + lane) }
{
    let mut all = [0; LANES];
    for lane in 0..LANES {
        all[lane] = get(w, start + lane);
    }
    all
}

#[inline(always)]
pub fn put_lanes(w: &mut Walker, start: usize, all: [u32; LANES])
    requires { start + LANES ≤ WORDS }
    ensures { (f : _) → Lists LANES all f → words w.new ≡ put_lanes start f (words w.old) }
{
    for lane in 0..LANES {
        put(w, start + lane, all[lane]);
    }
}

/// The least key, and its first lane.
#[inline(always)]
pub fn nearest(keys: [u32; LANES]) -> (u32, u32)
    ensures { (f : _) → Lists LANES keys f → (result.0 ≡ least f) × (result.1 ≡ nearest f) }
    ensures small { result.1 < LANES }
{
    let (least, mut first) = (least(&keys), LANES as u32 - 1);
    for later in 0..LANES - 1 {
        let lane = LANES - 2 - later;
        first = pick(least == keys[lane], lane as u32, first);
    }
    (least, first)
}

#[inline(always)]
fn least(keys: &[u32; LANES]) -> u32
    ensures { (f : _) → Lists LANES keys.now f → result ≡ least f }
{
    let (a, b, c, d) = (
        least_at(keys, 0),
        least_at(keys, 1),
        least_at(keys, 2),
        least_at(keys, 3),
    );
    let (e, f, g, h) = (
        least_at(keys, 4),
        least_at(keys, 5),
        least_at(keys, 6),
        least_at(keys, 7),
    );
    min(min(min(a, e), min(c, g)), min(min(b, f), min(d, h)))
}

/// The least key that any part has in this lane.
#[inline(always)]
fn least_at(keys: &[u32; LANES], lane: usize) -> u32
    requires { lane < 8 }
    ensures { result ≡ joined (λ a b. cond (ltb a b) a b) (words keys.now) lane }
{
    pick(PARTS == 1, keys[lane], min(keys[lane], keys[LAST + lane]))
}

#[inline(always)]
fn min(a: u32, b: u32) -> u32
    ensures { result ≡ cond (ltb a b) a b }
{
    pick(a < b, a, b)
}

#[inline(always)]
pub fn count_live(keys: [u32; LANES], end: u32) -> u32
    ensures { (f : _) → Lists LANES keys f → result ≡ count λ k. lt (float (f k)) (float end) }
{
    let (a, b) = (live_at(&keys, 0, end), live_at(&keys, 1, end));
    let (c, d) = (live_at(&keys, 2, end), live_at(&keys, 3, end));
    let (e, f) = (live_at(&keys, 4, end), live_at(&keys, 5, end));
    let (g, h) = (live_at(&keys, 6, end), live_at(&keys, 7, end));
    ((a + e) + (c + g)) + ((b + f) + (d + h))
}

#[inline(always)]
fn live_at(keys: &[u32; LANES], lane: usize, end: u32) -> u32
    requires { lane < 8 }
    ensures { result ≡ joined (λ a b. a + b) (λ k. live (words keys.now k) end) lane }
    ensures small { result ≤ 2 }
{
    live(keys[lane], end) + pick(PARTS == 1, 0, live(keys[LAST + lane], end))
}

#[inline(always)]
fn live(key: u32, end: u32) -> u32
    ensures { result ≡ live key end }
    ensures small { result ≤ 1 }
{
    Number::from_bits(key).below(Number::from_bits(end)) as u32
}

#[inline(always)]
pub fn soonest(hits: Hits) -> Hit
    ensures { result ≡ across sooner (hit hits) }
{
    let (a, b, c, d) = (
        hit_at(&hits, 0),
        hit_at(&hits, 1),
        hit_at(&hits, 2),
        hit_at(&hits, 3),
    );
    let (e, f, g, h) = (
        hit_at(&hits, 4),
        hit_at(&hits, 5),
        hit_at(&hits, 6),
        hit_at(&hits, 7),
    );
    sooner(
        sooner(sooner(a, e), sooner(c, g)),
        sooner(sooner(b, f), sooner(d, h)),
    )
}

#[inline(always)]
fn hit_at(hits: &Hits, lane: usize) -> Hit
    requires { lane < 8 }
    ensures { result ≡ joined sooner (hit hits.now) lane }
{
    let first = (hits.ends[lane], hits.causes[lane]);
    pick(
        PARTS == 1,
        first,
        sooner(first, (hits.ends[LAST + lane], hits.causes[LAST + lane])),
    )
}

#[inline(always)]
fn sooner(a: Hit, b: Hit) -> Hit
    ensures { result ≡ sooner a b }
{
    let swaps = Number::from_bits(b.0).below(Number::from_bits(a.0));
    (pick(swaps, b.0, a.0), pick(swaps, b.1, a.1))
}
