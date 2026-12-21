// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The same steps in Rattle. An unproved build runs these in place of the machine code.

use crate::shapes::{try_balls, try_boxes};
use crate::words::{Hit, Hits, count_live, get, get_lanes, nearest, put, put_lanes, soonest};
use crate::{CAUSE, DEAD, DEPTH, END, KEYS, LANES, LINK, NODES, PARTS, PLACE, Queue, TIME, Walker};
use core::hint::select_unpredictable as pick;

ghost { from Rattle.kernel.specs.Reference use tables_of };
ghost { use Rattle.kernel.specs.Steps as spec };
ghost { from Rattle.kernel.specs.Steps use across, crowd, words };

#[derive(Clone, Copy)]
pub struct Tree<'a> {
    pub boxes: &'a [[[f32; LANES]; 6]],
    pub links: &'a [[usize; LANES]],
    pub balls: &'a [[[f32; LANES]; 4]],
    pub enough: usize,
}

impl Tree<'_> {
    #[inline(always)]
    pub fn advance(
        self,
        order: &[u8; 512],
        turns: usize,
        walkers: &mut [Walker; 256],
        queues: &mut [Queue; 8],
    )
        requires { turns ≤ 256 × (length self.links.now ≡ length self.boxes.now) }
        ensures {
            crowd walkers.new queues.new
            ≡ spec.advanced (tables_of self) self.enough (words order.now)
                (crowd walkers.old queues.old) turns
        }
    {
        self.touch(order, turns, walkers);
        for turn in 0..turns {
            let number = order[turn];
            let w = &mut walkers[number as usize];
            let goes_on = self.step(w);
            let kind = get(w, LINK) as usize % 8;
            if goes_on {
                enqueue(&mut queues[kind], number);
            }
        }
    }

    /// Reads a few of the words that the steps will need, so that the misses overlap.
    #[inline(never)]
    fn touch(self, order: &[u8; 512], turns: usize, walkers: &[Walker; 256])
        requires { turns ≤ 256 × (length self.links.now ≡ length self.boxes.now) }
    {
        let mut seen = 0;
        for turn in 0..turns {
            let link = walkers[order[turn] as usize][LINK] as usize;
            let (index, kind) = (link / 8, link % 8);
            if kind == 0 && index < self.links.len() {
                let it = &self.boxes[index];
                let bits = it[0][0].to_bits() | it[2][0].to_bits() | it[4][0].to_bits();
                seen |= self.links[index][0] | bits as usize;
            } else if kind < 5 && index + kind <= self.balls.len() {
                for row in index..index + kind {
                    seen |= (self.balls[row][0][0] < self.balls[row][2][0]) as usize;
                }
            }
        }
        core::hint::black_box(seen);
    }

    #[inline(always)]
    fn step(self, w: &mut Walker) -> bool
        requires { length self.links.now ≡ length self.boxes.now }
        ensures { (words w.new, result) ≡ spec.step (tables_of self) self.enough (words w.old) }
    {
        let (link, depth) = (get(w, LINK), get(w, DEPTH));
        let (index, kind) = (link as usize / 8, link as usize % 8);
        if depth >= 16 {
            false
        } else if kind == 0 {
            index < self.links.len() && self.at_node(w)
        } else if kind < 5 {
            index + kind <= self.balls.len() && self.stop(self.in_rows(w, kind), w)
        } else if kind == 5 {
            self.stop((get(w, TIME), link), w)
        } else {
            kind == 7 && depth > 0 && self.pop(w, depth)
        }
    }

    #[inline(never)]
    fn at_node(self, w: &mut Walker) -> bool
        requires { words w.old spec.DEPTH < 16 × words w.old spec.LINK / 8 < length self.boxes.now }
        ensures { (words w.new, result) ≡ spec.at_node (tables_of self) (words w.old) }
    {
        let (link, depth) = (get(w, LINK), get(w, DEPTH));
        let (keys, any) = try_boxes(w, &self.boxes[link as usize / 8]);
        let top = depth as usize + 1;
        put_lanes(w, KEYS + LANES * top, keys);
        put(w, NODES + top, link);
        self.pop(w, depth + any as u32)
    }

    #[inline(never)]
    fn in_rows(self, w: &Walker, rows: usize) -> Hit
        requires { rows < 5 × words w.now spec.LINK / 8 + rows ≤ length self.balls.now }
        ensures { result ≡ across spec.sooner (spec.in_rows (tables_of self) (words w.now) rows) }
    {
        let mut hits = Hits {
            ends: [get(w, END); LANES],
            causes: [get(w, CAUSE); LANES],
        };
        for n in 0..rows {
            let row = get(w, LINK) as usize / 8 + n;
            hits = try_balls(w, &self.balls[row], row, hits);
        }
        soonest(hits)
    }

    #[inline(always)]
    fn stop(self, hit: Hit, w: &mut Walker) -> bool
        requires { words w.old spec.DEPTH < 16 }
        ensures { (words w.new, result) ≡ spec.stop (tables_of self) self.enough hit (words w.old) }
    {
        let depth = get(w, DEPTH);
        put(w, CAUSE, hit.1);
        put(w, END, hit.0);
        self.enough <= hit.0 as usize && self.pop(w, depth)
    }

    #[inline(never)]
    fn pop(self, w: &mut Walker, depth: u32) -> bool
        requires { depth ≤ 16 }
        ensures { (words w.new, result) ≡ spec.pop (tables_of self) depth (words w.old) }
    {
        let start = KEYS + LANES * depth as usize;
        let keys = get_lanes(w, start);
        let (time, lane) = nearest(keys);
        let live = count_live(keys, get(w, END));
        let place = lane.wrapping_add(get(w, NODES + depth as usize).wrapping_mul(PARTS as u32));
        if self.links.len() <= place as usize / LANES {
            return false;
        }
        let link = self.links[place as usize / LANES][place as usize % LANES] % 0x1_0000_0000;
        put(w, TIME, time);
        put(w, start + lane as usize, DEAD);
        put(w, PLACE, place);
        put(w, DEPTH, depth.saturating_sub((live < 2) as u32));
        put(w, LINK, pick(live == 0, 7, link as u32));
        true
    }
}

#[inline(always)]
fn enqueue(queue: &mut Queue, walker: u8)
    ensures {
        let n = words queue.old 255 in
        words queue.new ≡ spec.put 255 ((n + 1) % 256) (spec.put n walker (words queue.old))
    }
{
    let count = queue[255];
    queue[count as usize] = walker;
    queue[255] = count.wrapping_add(1);
}
