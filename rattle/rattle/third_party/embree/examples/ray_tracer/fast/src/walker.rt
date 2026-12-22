// Copyright 2009-2021 Intel Corporation
// SPDX-License-Identifier: Apache-2.0
// Modified by Anthropic, 2026-12-14

//! From a ray to one of the kernel's walkers, and back.

use crate::rays::{FAR, Rays, Wanted};
use crate::tree::{BALL, NOTHING, Tree};
use kernel::{CAUSE, DEAD, DEPTH, END, KEYS, LANES, LINK, NODES, PLACE, Walker};
use lanes::{Floats, Indices, Vectors};

ghost { from Rattle.fast.specs.Crowds use Follows, IsGuide, IsReport };
ghost { from Rattle.fast.specs.Refines use course, far, triple };
ghost { from Rattle.fast.specs.Walkers use AreDead, IsNumberOf, IsSpreadOf, Writes };
ghost { from Rattle.kernel.specs.Steps use LANES, WORDS, put, words };
ghost { from Rattle.kernel.specs.Tests use float };
ghost { from Rattle.lanes.specs.Lanes use nought };
ghost { from std.Bool use cond };

#[derive(Clone, Copy)]
pub struct Guide<'a> {
    pub tree: &'a Tree,
    pub things: &'a [optics::Thing],
    pub wanted: Wanted,
}

#[derive(Clone, Copy)]
pub struct Report {
    pub is_done: bool,
    pub t: f32,
    pub thing: u32,
}

impl<level l> Guide<'_>
where
    l >= 1,
    logic l
{
    #[inline(always)]
    pub fn start(self, walker: &mut Walker, rays: &Rays, lane: usize)
        requires { IsGuide self × lane < 8 }
        ensures { Follows self (course rays.now lane) (words walker.new) }
    {
        let scaled = rays.from * rays.inverse;
        empty(walker);
        write(walker, 0, &rays.inverse, lane);
        write(walker, 3, &scaled, lane);
        write(walker, 6, &rays.from, lane);
        write(walker, 9, &rays.toward, lane);
        set(walker, END, FAR.to_bits());
        set(walker, LINK, self.tree.root as u32);
        set(walker, DEPTH, 0);
        set(walker, CAUSE, 1);
        set(walker, NODES, 0);
    }

    /// The kernel leaves a ball that is alone in its box, since few are.
    #[inline(never)]
    pub fn meet_ball(self, walker: &mut Walker)
        requires { IsGuide self }
        ensures {
            (it : _) → Follows self it (words walker.old) → Follows self it (words walker.new)
        }
    {
        let link = get(walker, LINK);
        let place = get(walker, PLACE) as usize;
        if link as usize % 8 != BALL || self.tree.boxes.len() <= place / LANES {
            return;
        }
        let meeting = self
            .tree
            .box_at(place / LANES, place % LANES)
            .meet_ball(&spread(walker));
        if let Some(lane) = meeting.met.lanes().next() {
            set(walker, END, bits(&meeting.t, lane));
            set(walker, CAUSE, link - 1);
        }
        set(walker, LINK, NOTHING as u32);
    }

    /// The tests on a walker's words mustn't branch, since they are hard to predict.
    #[inline(always)]
    pub fn report(self, walker: &Walker) -> Report
        requires { IsGuide self }
        ensures { IsReport self (words walker.now) result }
    {
        let is_done = (get(walker, LINK) as usize % 8 == NOTHING) & (get(walker, DEPTH) == 0);
        let end = get(walker, END);
        let t = f32::from_bits(end);
        if let Wanted::Any = self.wanted {
            let is_dark = t < FAR;
            return Report {
                is_done: is_done | is_dark,
                t: far_unless(is_dark),
                thing: 0,
            };
        }
        let cause = get(walker, CAUSE);
        Report {
            is_done,
            t,
            thing: self.number(cause as usize).min(self.things.len()) as u32,
        }
    }

    #[inline(always)]
    fn number(self, cause: usize) -> usize
        ensures { IsNumberOf self.tree.now cause result }
    {
        let row = [cause / (2 * LANES), 0][cause % 2];
        let has_row = row < self.tree.numbers.len();
        let ball = if has_row {
            self.tree.number_at(row, cause / 2 % LANES)
        } else {
            0
        };
        [ball, cause / 8][cause % 2]
    }
}

#[inline(always)]
fn far_unless(is_dark: bool) -> f32
    ensures { result ≡ cond is_dark nought far }
{
    f32::from_bits(FAR.to_bits() * !is_dark as u32)
}

#[inline(always)]
fn get(walker: &Walker, at: usize) -> u32
    requires { at < WORDS }
    ensures { result ≡ words walker.now at }
{
    walker[at]
}

#[inline(always)]
fn set(walker: &mut Walker, at: usize, word: u32)
    requires { at < WORDS }
    ensures { words walker.new ≡ put at word (words walker.old) }
{
    walker[at] = word;
}

#[inline(always)]
fn empty(walker: &mut Walker)
    ensures { AreDead (words walker.new) LANES }
{
    for lane in 0..LANES {
        set(walker, KEYS + lane, DEAD);
    }
}

#[inline(always)]
fn bits(floats: &Floats, lane: usize) -> u32
    requires { lane < 8 }
    ensures { float result ≡ floats.now lane }
{
    floats.get(lane).to_bits()
}

#[inline(always)]
fn write(walker: &mut Walker, at: usize, v: &Vectors, lane: usize)
    requires { at < 12 × lane < 8 }
    ensures { Writes at (triple v.now lane) (words walker.old) (words walker.new) }
{
    set(walker, at, bits(&v.x, lane));
    set(walker, at + 1, bits(&v.y, lane));
    set(walker, at + 2, bits(&v.z, lane));
}

/// The walker's ray, in every lane.
#[inline(always)]
fn spread(walker: &Walker) -> Rays
    ensures { IsSpreadOf (words walker.now) result }
{
    Rays {
        inverse: Vectors {
            x: all(walker, 0),
            y: all(walker, 1),
            z: all(walker, 2),
        },
        from: Vectors {
            x: all(walker, 6),
            y: all(walker, 7),
            z: all(walker, 8),
        },
        toward: Vectors {
            x: all(walker, 9),
            y: all(walker, 10),
            z: all(walker, 11),
        },
        t: all(walker, END),
        thing: Indices::all(0),
    }
}

#[inline(always)]
fn all(walker: &Walker, at: usize) -> Floats
    requires { at < WORDS }
    ensures { result ≡ λ _. float (words walker.now at) }
{
    Floats::all(f32::from_bits(get(walker, at)))
}
