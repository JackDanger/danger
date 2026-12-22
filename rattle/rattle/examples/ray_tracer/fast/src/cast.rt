// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Rays go down the tree as one beam, then as packets, and at last alone.

use crate::PACKETS;
use crate::beam::Beam;
use crate::lone::{DEPTH, Entry, Lone, Stack, Stop};
use crate::rays::{Rays, Wanted};
use crate::tree::{BALL, BLOCK, NODE, ROWS, Tree};
use kernel::PARTS;
use lanes::{Floats, Set};

ghost { from Rattle.fast.specs.Casts use IsCast, IsGrown };
ghost {
  from Rattle.fast.specs.Walks use
    Entered, Followed, IsBranch, IsNode, IsRow, Swept, SweptRow, Tested, TestedBall
};
ghost { from Rattle.kernel.specs.Steps use LANES, PARTS };

/// Rays are quicker alone if there are only this many, and a few more for each of their packets.
const FEW: usize = 8;
const MORE_AT_NODES: usize = 2;
const MORE_AT_ROWS: usize = 4;
/// In a tree with fewer nodes, the way down is seldom long enough to pay for leaving a packet.
const SMALL: usize = 64;
/// By kind of link. Single things go first, since they are quick to try and may hide the rest.
const WORK: [f32; 8] = [1.0, 1.0, 1.0, 1.0, 1.0, 0.0, 0.0, 0.0];

type Bundle = [Rays; PACKETS];

#[derive(Clone, Copy)]
struct Walk<'a> {
    tree: &'a Tree,
    beam: &'a Beam,
    wanted: Wanted,
}

impl<level l> Tree
where
    l >= 1,
    logic l
{
    /// Shortens each ray to the thing in its way. The spec doesn't say how to find that.
    pub fn cast(&self, rays: &mut Bundle, packets: Set, wanted: Wanted)
        requires { IsGrown self.now }
        ensures { IsCast self.now wanted packets rays.old rays.new }
    {
        if !packets.is_empty() {
            let walk = Walk {
                tree: self,
                beam: &Beam::around(rays, packets),
                wanted,
            };
            let mut stack = [Entry { link: 0, t: 0.0 }; DEPTH];
            walk.sweep(walk.tree.root, rays, packets, &mut stack);
        }
    }
}

impl<level l> Walk<'_>
where
    l >= 1,
    logic l
{
    /// The beam tries eight boxes at once, and the packets only try those that it meets.
    fn sweep(&self, link: usize, rays: &mut Bundle, packets: Set, stack: &mut Stack)
        requires { IsBranch self.now.tree.now link }
        ensures { Swept self.now link packets rays.old rays.new }
    {
        if link % 8 != NODE {
            return self.sweep_rows(link, rays, packets);
        }
        let node = link / 8;
        for part in 0..PARTS {
            let boxes = self.tree.boxes_at(node, part);
            let keys = self.order(node, part, boxes.gaps(rays[packets.last()].from.spread(0)));
            for lane in self.beam.meet(&boxes).lanes_by(keys) {
                let below = self.tree.link_at(node, 8 * part + lane);
                if below % 8 <= ROWS {
                    let left = self.enter(node, 8 * part + lane, below, rays, packets, stack);
                    if !left.is_empty() {
                        self.sweep(below, rays, left, stack);
                    }
                } else {
                    self.test(node, 8 * part + lane, rays, packets);
                }
            }
        }
    }

    /// Near things hide far ones. The rays start close together, so one order suits them all.
    #[inline(always)]
    fn order(&self, node: usize, part: usize, gaps: Floats) -> Floats
        requires { node < length self.now.tree.now.links × part < PARTS }
    {
        let (links, mut work) = (&self.tree.links[node], [0.0; 8]);
        for lane in 0..8 {
            work[lane] = WORK[links[8 * part + lane] % 8];
        }
        Floats::from_array(work) * (gaps + Floats::all(1e-9))
    }

    /// Gives the packets that still have to go below this box.
    #[inline(never)]
    fn enter(
        &self,
        node: usize,
        lane: usize,
        below: usize,
        rays: &mut Bundle,
        packets: Set,
        stack: &mut Stack,
    ) -> Set
        requires { IsNode self.now.tree.now node × IsBranch self.now.tree.now below × lane < LANES }
        ensures { Entered self.now node lane below packets result rays.old rays.new }
    {
        // If all of one packet goes in, it is seldom worth asking the others.
        let bounds = self.tree.box_at(node, lane);
        if bounds.meet(&rays[packets.last()]).met.lanes().len() == 8 {
            return packets;
        }
        let (mut inside, mut lanes, mut count) = (Set::none(), [Set::none(); PACKETS], 0usize);
        for k in packets {
            let met = bounds.meet(&rays[k]).met.lanes();
            inside.insert_if(!met.is_empty(), k);
            lanes[k] = met;
            count = count.wrapping_add(met.len());
        }
        if are_many(count, inside, below, self.tree) {
            return inside;
        }
        for packet in inside {
            for ray in lanes[packet] {
                if !self.follow(below, rays, packet, ray, stack) {
                    return packets;
                }
            }
        }
        Set::none()
    }

    /// Takes one ray out of its packet and puts it back. Says whether it got to the end.
    #[inline(never)]
    fn follow(
        &self,
        link: usize,
        rays: &mut Bundle,
        packet: usize,
        ray: usize,
        stack: &mut Stack,
    ) -> bool
        requires { IsBranch self.now.tree.now link × packet < 32 × ray < 8 }
        ensures { Followed self.now link packet ray result rays.old rays.new }
    {
        let it = &mut rays[packet];
        let start = Stop {
            t: it.t.get(ray),
            thing: it.thing.get(ray),
        };
        let lone = Lone {
            tree: self.tree,
            wanted: self.wanted,
            rays: it.spread(ray),
            start,
        };
        let (stop, is_done) = lone.walk(link, stack);
        it.t.set(ray, stop.t);
        it.thing.set(ray, stop.thing);
        is_done
    }

    #[inline(never)]
    fn test(&self, node: usize, lane: usize, rays: &mut Bundle, packets: Set)
        requires { IsNode self.now.tree.now node × lane < LANES }
        ensures { Tested self.now node lane packets rays.old rays.new }
    {
        let (bounds, link) = (self.tree.box_at(node, lane), self.tree.link_at(node, lane));
        let (kind, thing, wanted) = (link % 8, link / 8, self.wanted);
        if kind == BLOCK {
            for k in packets {
                let meeting = bounds.meet(&rays[k]);
                rays[k].stop(meeting, thing, wanted);
            }
        } else if kind == BALL {
            for j in packets {
                let meeting = bounds.meet_ball(&rays[j]);
                rays[j].stop(meeting, thing, wanted);
            }
        }
    }

    #[inline(never)]
    fn sweep_rows(&self, link: usize, rays: &mut Bundle, packets: Set)
        requires { IsBranch self.now.tree.now link × 0 < link % 8 }
        ensures { Swept self.now link packets rays.old rays.new }
    {
        for n in PARTS * (link / 8)..PARTS * (link / 8 + link % 8) {
            self.sweep_row(n / PARTS, n % PARTS, rays, packets);
        }
    }

    #[inline(always)]
    fn sweep_row(&self, row: usize, part: usize, rays: &mut Bundle, packets: Set)
        requires { IsRow self.now.tree.now row × part < PARTS }
        ensures { SweptRow self.now row part packets rays.old rays.new }
    {
        for lane in self
            .beam
            .meet(&self.tree.balls_at(row, part).boxes())
            .lanes()
        {
            self.test_ball(row, 8 * part + lane, rays, packets);
        }
    }

    #[inline(never)]
    fn test_ball(&self, row: usize, lane: usize, rays: &mut Bundle, packets: Set)
        requires { IsRow self.now.tree.now row × lane < LANES }
        ensures { TestedBall self.now row lane packets rays.old rays.new }
    {
        let (ball, thing) = (self.tree.ball_at(row, lane), self.tree.number_at(row, lane));
        let wanted = self.wanted;
        for k in packets {
            let meeting = ball.meet(&rays[k]);
            rays[k].stop(meeting, thing, wanted);
        }
    }
}

#[inline(always)]
fn are_many(rays: usize, packets: Set, link: usize, tree: &Tree) -> bool {
    if tree.links.len() < SMALL {
        return rays > packets.len();
    }
    let (at_nodes, at_rows) = (MORE_AT_NODES * packets.len(), MORE_AT_ROWS * packets.len());
    rays > FEW + if link % 8 == NODE { at_nodes } else { at_rows }
}
