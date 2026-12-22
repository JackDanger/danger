// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One ray takes every lane, so it tries eight boxes or balls at once. All of this becomes one
//! loop, which keeps the ray in registers.

use crate::balls::Balls;
use crate::rays::{Meeting, Rays, Wanted};
use crate::tree::{BALL, BLOCK, NODE, ROWS, Tree};
use kernel::{LANES, PARTS};
use lanes::Floats;

ghost {
  from Rattle.fast.specs.Lone use
    AreNamed, Gains, Grows, IsChild, IsEven, IsHit, IsSafe, IsStop, IsUntil, IsWay, Pushes, Visits,
    Walked
};
ghost { from Rattle.fast.specs.Walks use Below, InLane, InRow, IsBranch };
ghost { from Rattle.kernel.specs.Steps use PARTS };

/// A ray that needs more room or more steps gives up, and goes on in its packet.
pub const DEPTH: usize = 64;
const STEPS: u32 = 1 << 20;

#[derive(Clone, Copy)]
pub struct Lone<'a> {
    pub tree: &'a Tree,
    pub wanted: Wanted,
    pub rays: Rays,
    pub start: Stop,
}

/// Where the ray ends, as far as is known.
#[derive(Clone, Copy)]
pub struct Stop {
    pub t: f32,
    pub thing: usize,
}

/// A link that is yet to be followed, and when the ray enters its box.
#[derive(Clone, Copy)]
pub struct Entry {
    pub link: usize,
    pub t: f32,
}

pub type Stack = [Entry; DEPTH];

#[derive(Clone, Copy)]
pub struct Way {
    pub stop: Stop,
    pub depth: usize,
}

impl<level l> Lone<'_>
where
    l >= 1,
    logic l
{
    #[inline(always)]
    pub fn walk(&self, top: usize, stack: &mut Stack) -> (Stop, bool)
        requires { IsEven self.now × IsBranch self.now.tree.now top }
        ensures { Walked self.now top result.0 result.1 }
    {
        let (mut way, mut link, mut is_due) = (
            Way {
                stop: self.start,
                depth: 0,
            },
            top,
            true,
        );
        for step in 0..STEPS {
            if is_due {
                way = self.visit(link, way, stack);
            }
            if way.depth == 0 {
                return (way.stop, true);
            }
            if way.depth >= DEPTH {
                return (way.stop, false);
            }
            way.depth -= 1;
            let entry = stack[way.depth];
            link = entry.link;
            is_due = entry.t < way.stop.t;
        }
        (way.stop, false)
    }

    #[inline(always)]
    fn visit(&self, link: usize, mut way: Way, stack: &mut Stack) -> Way
        requires { IsWay self.now way stack.old × IsBranch self.now.tree.now link }
        ensures { Visits self.now link way stack.old result stack.new }
    {
        if link % 8 != NODE {
            return Way {
                stop: self.rows(link, way.stop),
                depth: way.depth,
            };
        }
        // The links are read first, so that memory fetches them along with the boxes.
        let node = link / 8;
        let links = self.tree.links[node];
        for part in 0..PARTS {
            let Meeting { met, t } = self.tree.boxes_at(node, part).meet(&self.until(way.stop));
            for lane in met.lanes() {
                if way.depth >= DEPTH {
                    return way;
                }
                let it = Entry {
                    link: links[8 * part + lane],
                    t: t.get(lane),
                };
                way = self.child(node, 8 * part + lane, it, way, stack);
            }
        }
        way
    }

    #[inline(always)]
    fn child(&self, node: usize, lane: usize, it: Entry, way: Way, stack: &mut Stack) -> Way
        requires { IsWay self.now way stack.old × IsChild self.now node lane it × way.depth < 64 }
        ensures {
            Grows self.now (InLane self.now.tree.now node lane) way stack.old result stack.new
        }
    {
        let (kind, thing, depth) = (it.link % 8, it.link / 8, way.depth);
        if kind <= ROWS {
            push(stack, depth, it);
            return Way {
                stop: way.stop,
                depth: depth + 1,
            };
        }
        if kind == BLOCK {
            return Way {
                stop: self.nearer(way.stop, it.t, thing),
                depth,
            };
        }
        if kind == BALL {
            let ball = Balls::inside(&self.tree.box_at(node, lane));
            return Way {
                stop: self.balls(ball, &[thing; LANES], 0, way.stop),
                depth,
            };
        }
        way
    }

    #[inline(always)]
    fn rows(&self, link: usize, mut stop: Stop) -> Stop
        requires { IsStop self.now stop × IsBranch self.now.tree.now link × 0 < link % 8 }
        ensures { Gains self.now (Below self.now.tree.now link) stop result }
    {
        for n in PARTS * (link / 8)..PARTS * (link / 8 + link % 8) {
            let (row, part) = (n / PARTS, n % PARTS);
            stop = self.balls(
                self.tree.balls_at(row, part),
                &self.tree.numbers[row],
                part,
                stop,
            );
        }
        stop
    }

    #[inline(always)]
    fn balls(&self, balls: Balls, numbers: &[usize; LANES], part: usize, mut stop: Stop) -> Stop
        requires { IsStop self.now stop × AreNamed self.now balls numbers.now part × part < PARTS }
        ensures { Gains self.now (InRow balls) stop result }
    {
        let Meeting { met, t } = balls.meet(&self.until(stop));
        for lane in met.lanes() {
            stop = self.nearer(stop, t.get(lane), numbers[8 * part + lane]);
        }
        stop
    }

    #[inline(always)]
    fn nearer(&self, stop: Stop, t: f32, thing: usize) -> Stop
        requires { IsStop self.now stop × IsHit self.now t thing }
        ensures { Gains self.now (IsSafe self.now t) stop result }
    {
        if !(t < stop.t) {
            return stop;
        }
        match self.wanted {
            Wanted::First => Stop { t, thing },
            Wanted::Any => Stop { t: 0.0, thing },
        }
    }

    #[inline(always)]
    fn until(&self, stop: Stop) -> Rays
        ensures { IsUntil self.now stop result }
    {
        Rays {
            t: Floats::all(stop.t),
            ..self.rays
        }
    }
}

/// The nearer of the last two goes on top. That takes no branch, and is as good as sorting.
#[inline(always)]
fn push(stack: &mut Stack, depth: usize, it: Entry)
    requires { depth < 64 }
    ensures { Pushes depth it stack.old stack.new }
{
    let under = depth.saturating_sub(1);
    let top = stack[under];
    stack[depth] = top;
    let place = depth.saturating_sub((top.t < it.t) as usize);
    stack[place] = it;
}
