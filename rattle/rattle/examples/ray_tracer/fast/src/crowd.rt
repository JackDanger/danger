// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Rays that have scattered in a big scene go down the tree in turns, through the kernel.
//!
//! Any order of turns keeps each walker right, so no contract mentions the queues. A packet whose
//! walkers don't all get to the end is cast the usual way.

use crate::PACKETS;
use crate::rays::{FAR, Rays, Wanted};
use crate::tree::BALL;
use crate::walker::Guide;
use kernel::{Queue, WORDS, Walker};
use lanes::{Indices, Set};
use machine::advance;

ghost { from Rattle.fast.specs.Casts use IsCastIn };
ghost { from Rattle.fast.specs.Crowds use AllFollow, AllKeep, Enters, IsGuide, Leaves };
ghost { from Rattle.fast.specs.Trees use IsTree };

/// A smaller tree stays in the cache, and a larger one's links may not fit in a walker.
pub const FEWEST: usize = 300_000;
const MOST: usize = 1 << 27;
/// So many walk at once, since a queue counts in one byte.
const ROOM: usize = 240;
const ROUNDS: usize = 100_000;

pub type Bundle = [Rays; PACKETS];

#[derive(Clone, Copy)]
#[repr(C, align(64))]
pub struct Crowd {
    pub walkers: [Walker; 256],
}

/// Who steps next, and who has yet to begin.
#[derive(Clone, Copy)]
struct Turns {
    order: [u8; 512],
    queues: [Queue; 8],
    fresh: [u8; 256],
    waiting: usize,
}

impl<level l> Crowd
where
    l >= 1,
    logic l
{
    pub fn new() -> Crowd {
        Crowd {
            walkers: [[0; WORDS]; 256],
        }
    }

    #[inline(never)]
    pub fn cast(&mut self, guide: Guide, bounce: usize, rays: &mut Bundle, packets: Set)
        requires { IsTree guide.things.now guide.tree.now }
        ensures { IsCastIn guide.things.now guide.wanted packets rays.old rays.new }
    {
        let Guide {
            tree,
            things,
            wanted,
        } = guide;
        let size = things.len().max(tree.boxes.len()).max(tree.balls.len());
        if (bounce == 0) | (size < FEWEST) | (MOST <= size) {
            return tree.cast(rays, packets, wanted);
        }
        let mut turns = Turns {
            order: [0; 512],
            queues: [[0; 256]; 8],
            fresh: [0; 256],
            waiting: 0,
        };
        for k in packets {
            self.enter(guide, k, &rays[k], &mut turns);
        }
        self.walk(guide, &mut turns);
        let mut stuck = Set::none();
        for j in packets {
            let is_done = self.leave(guide, j, &mut rays[j]);
            stuck.insert_if(!is_done, j);
        }
        tree.cast(rays, stuck, wanted);
    }

    #[inline(never)]
    fn enter(&mut self, guide: Guide, k: usize, rays: &Rays, turns: &mut Turns)
        requires { IsGuide guide × k < 32 }
        ensures { Enters guide k rays.now (λ _. false) self.old self.new }
    {
        for lane in rays.escaped().lanes() {
            guide.start(&mut self.walkers[8 * k + lane], rays, lane);
            turns.admit((8 * k + lane) as u8);
        }
    }

    #[inline(never)]
    fn walk(&mut self, guide: Guide, turns: &mut Turns)
        requires { IsGuide guide }
        ensures { AllKeep guide self.old self.new }
    {
        let tree = guide.tree;
        let (boxes, links, balls) = (
            tree.boxes.as_slice(),
            tree.links.as_slice(),
            tree.balls.as_slice(),
        );
        let enough = if let Wanted::Any = guide.wanted {
            FAR.to_bits() as usize
        } else {
            0
        };
        for round in 0..ROUNDS {
            for i in 0..turns.queues[BALL][255] as usize {
                guide.meet_ball(&mut self.walkers[turns.queues[BALL][i] as usize]);
            }
            let count = turns.line_up();
            if count == 0 {
                return;
            }
            let Turns { order, queues, .. } = turns;
            advance(
                order,
                count,
                &mut self.walkers,
                queues,
                boxes,
                links,
                balls,
                enough,
            );
        }
    }

    #[inline(never)]
    fn leave(&self, guide: Guide, k: usize, rays: &mut Rays) -> bool
        requires { IsGuide guide × k < 32 × AllFollow guide self.now k rays.old (λ _. false) }
        ensures { Leaves guide result rays.old rays.new }
    {
        let (mut t, mut things, mut is_done) = (rays.t, [0; 8], true);
        for lane in rays.escaped().lanes() {
            let report = guide.report(&self.walkers[8 * k + lane]);
            t.set(lane, report.t);
            things[lane] = report.thing;
            is_done &= report.is_done;
        }
        if is_done {
            rays.t = t;
            rays.thing = Indices::from_array(things);
        }
        is_done
    }
}

impl Turns {
    #[inline(always)]
    fn admit(&mut self, walker: u8) {
        self.fresh[self.waiting % 256] = walker;
        self.waiting = self.waiting % 256 + 1;
    }

    /// The first few get no prefetch. So the last kinds come first, since they need none.
    #[inline(never)]
    fn line_up(&mut self) -> usize
        ensures { result ≤ 256 }
    {
        let mut count = 0;
        for back in 0..8 {
            let queue = &mut self.queues[7 - back];
            self.order[count..count + 64].copy_from_slice(&queue[..64]);
            if 64 < queue[255] {
                self.order[count..count + 256].copy_from_slice(queue);
            }
            count = (count + queue[255] as usize).min(256);
            queue[255] = 0;
        }
        let joining = self.waiting.min(ROOM.saturating_sub(count));
        self.waiting -= joining;
        for i in 0..joining {
            self.order[count + i] = self.fresh[self.waiting.wrapping_add(i) % 256];
        }
        count + joining
    }
}
