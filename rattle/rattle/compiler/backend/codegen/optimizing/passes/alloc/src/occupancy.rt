// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which registers are in use at each program point, as a bit set: general registers are bits 0 to
//! 31 and vector registers bits 32 to 63. Long ranges are marked and queried 64 points at a time.

ghost { from Rattle.register_alloc.specs.TheConstants use order-POINTS as POINTS };

use crate::order::POINTS;
use ids::Class;

pub const GROUP: u32 = 64;

const GROUPS: usize = POINTS / 64 + 1;

#[derive(Drop)]
pub struct Occupancy {
    pub points: [u64; POINTS],
    /// In use at every point of the group.
    pub all: [u64; GROUPS],
    /// In use at some point of the group.
    pub any: [u64; GROUPS],
}

/// All the bits of a class.
pub fn bits(class: Class) -> u64
    ensures { (0 < result) × (result < 2 ^ 64) }
{
    match class {
        Class::Int => 0x0000_0000_ffff_ffff,
        Class::Float | Class::Low | Class::High => 0xffff_ffff_0000_0000,
    }
}

impl Occupancy {
    pub fn clear(&mut self, points: u32)
        requires { points ≤ POINTS }
    {
        for p in 0..points {
            self.points[p as usize] = 0;
        }
        for p in 0..points / GROUP + 1 {
            self.all[p as usize] = 0;
            self.any[p as usize] = 0;
        }
    }

    /// Clears all but the points, which `start_at` sets.
    pub fn clear_groups(&mut self, points: u32)
        requires { points ≤ POINTS }
    {
        for p in 0..points / GROUP + 1 {
            self.all[p as usize] = 0;
            self.any[p as usize] = 0;
        }
    }

    /// Sets what one point holds at first.
    pub fn start_at(&mut self, point: u32, set: u64)
        requires { point < POINTS }
    {
        self.any[(point / GROUP) as usize] |= set;
        self.points[point as usize] = set;
    }

    pub fn copy(&mut self, from: &Occupancy, points: u32)
        requires { points ≤ POINTS }
    {
        for p in 0..points {
            self.points[p as usize] = from.points[p as usize];
        }
        for p in 0..points / GROUP + 1 {
            self.all[p as usize] = from.all[p as usize];
            self.any[p as usize] = from.any[p as usize];
        }
    }

    pub fn at(&self, point: u32) -> u64
        requires { point < POINTS }
    {
        self.points[point as usize] | self.all[(point / GROUP) as usize]
    }

    pub fn mark(&mut self, start: u32, end: u32, set: u64)
        requires { end ≤ POINTS }
    {
        let mut p = start;
        while p < end {
            let group = (p / GROUP) as usize;
            let next = p - p % GROUP + GROUP;
            self.any[group] |= set;
            if next > end {
                self.mark_points(p, end, set);
                return;
            }
            if p % GROUP == 0 {
                self.all[group] |= set;
            } else {
                self.mark_points(p, next, set);
            }
            p = next;
        }
    }

    fn mark_points(&mut self, start: u32, end: u32, set: u64)
        requires { end ≤ POINTS }
    {
        for p in start..end {
            self.points[p as usize] |= set;
        }
    }

    /// The registers in use at some point from `start` up to `end`.
    pub fn within(&self, start: u32, end: u32) -> u64
        requires { end ≤ POINTS }
    {
        !self.free_within(u64::MAX, start, end)
    }

    /// The registers of `set` that are free at each point from `start` up to `end`. The walk ends
    /// where none is left.
    pub fn free_within(&self, set: u64, start: u32, end: u32) -> u64
        requires { end ≤ POINTS }
    {
        let mut left = set;
        let mut p = start;
        while p < end && left != 0 {
            let group = (p / GROUP) as usize;
            let next = p - p % GROUP + GROUP;
            if next > end {
                return self.free_in_group(left, p, end);
            }
            if p % GROUP == 0 {
                left &= !self.any[group];
            } else {
                left = self.free_in_group(left, p, next);
            }
            p = next;
        }
        left
    }

    /// The same for points of one group.
    fn free_in_group(&self, set: u64, start: u32, end: u32) -> u64
        requires { (start < end) × (end ≤ POINTS) }
    {
        let left = set & !self.all[(start / GROUP) as usize];
        if left == 0 {
            return 0;
        }
        left & !self.points_within(start, end)
    }

    fn points_within(&self, start: u32, end: u32) -> u64
        requires { end ≤ POINTS }
    {
        let mut set = 0;
        for p in start..end {
            set |= self.points[p as usize];
        }
        set
    }
}
