//===- LiveInterval.cpp - Live Interval Representation --------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! Coalescing: the two sides of a move become one bundle if they never hold different values at
//! once.

ghost { from Rattle.register_alloc.specs.Cursors use ChainOk, Placed };
ghost { from Rattle.register_alloc.specs.Input use Numbered, Shaped };
ghost { from Rattle.register_alloc.specs.Ranges use Linked, OriginOk, Ranged, Same };
ghost { from Rattle.wide_low.specs.TheConstants use BLOCKS };

use crate::order::{Link, Order};
use crate::regions::Regions;
use crate::vregs::{Kind, LiveRange, MAX_VREGS, Origin, VReg, VRegs};
use ids::Label;
use low_func::rows;
use support::sort;
use wide_low::{BLOCKS, Func, Inst};

/// Whether the range starts with a value that bundle `b` already holds. Two values live into a
/// block also overlap where the later one was defined, so only the function's entry needs a check.
fn continues(vs: &VRegs, range: LiveRange, b: VReg) -> bool
    requires { Ranged vs.now × OriginOk vs.now.count range.origin }
{
    match range.origin {
        Origin::LiveIn => range.start != 0,
        Origin::Copy { of } => vs.root(of).id == b.id,
        Origin::Removable | Origin::Computed => false,
    }
}

/// Whether the later of two overlapping ranges starts with a value of its own.
fn overlap_conflicts(vs: &VRegs, x: LiveRange, y: LiveRange, a: VReg, b: VReg) -> bool
    requires { Ranged vs.now × OriginOk vs.now.count x.origin × OriginOk vs.now.count y.origin }
{
    let later = if x.start < y.start { y } else { x };
    !continues(vs, later, a) && !continues(vs, later, b)
}

/// The last ranges of a bundle that start no later than another's first and last do.
#[derive(Clone, Copy)]
struct Places {
    near: Link,
    far: Link,
}

/// Whether one bundle is defined where the other is live, other than by a copy of either. The ranges
/// of `a` before `near` end before `b` starts.
fn interfere(vs: &VRegs, a: VReg, at: Places, b: VReg) -> bool
    requires {
        Ranged vs.now
        × Linked vs.now.nranges at.near
        × Linked vs.now.nranges at.far
        × (b.id < vs.now.count)
    }
{
    let mut walk_a = vs.ranges_from(at.near);
    let mut walk_b = vs.ranges(b);
    let mut at_a = vs.next(&mut walk_a);
    let mut at_b = vs.next(&mut walk_b);
    let mut left = 2 * vs.nranges + 2;
    while left > 0 {
        left -= 1;
        let Some(x) = at_a else {
            return false;
        };
        let Some(y) = at_b else {
            return false;
        };
        if x.start < y.end && y.start < x.end && overlap_conflicts(vs, x, y, a, b) {
            return true;
        }
        if x.end <= y.end {
            if starts_by(vs, at.far, y.start) && !starts_by(vs, at.far, x.start) {
                walk_a = vs.ranges_from(at.far);
            }
            at_a = vs.next(&mut walk_a);
        } else {
            at_b = vs.next(&mut walk_b);
        }
    }
    // Each turn takes a row, so the count does not run out; if it did, keeping them apart is safe.
    true
}

fn starts_before(vs: &VRegs, a: Link, b: Link) -> bool
    requires { Ranged vs.now × Linked vs.now.nranges a × Linked vs.now.nranges b }
{
    match a {
        Link::End => false,
        Link::To { row } => match b {
            Link::End => true,
            Link::To { row: other } => {
                vs.ranges[row as usize].start < vs.ranges[other as usize].start
            }
        },
    }
}

/// Adds a range that starts no earlier than the bundle's last. If it touches the last and only
/// continues the bundle's value, the last one grows instead. Says whether the row joined the chain.
fn append(vs: &mut VRegs, b: VReg, row: u32) -> bool
    requires { Ranged vs.old × (b.id < vs.old.count) × (row < vs.old.nranges) }
    ensures { Ranged vs.new × Same vs.old vs.new }
{
    let last = vs.lasts[b.id as usize] as usize;
    let new = vs.ranges[row as usize];
    if new.start > vs.ranges[last].end || !continues(vs, new, b) {
        vs.ranges[last].next = Link::To { row };
        vs.lasts[b.id as usize] = row;
        return true;
    }
    if new.end > vs.ranges[last].end {
        vs.ranges[last].end = new.end;
    }
    false
}

/// A row that is in no chain ends at 0.
fn mark_left(vs: &mut VRegs, row: u32)
    requires { Ranged vs.old × (row < vs.old.nranges) }
    ensures { Ranged vs.new × Same vs.old vs.new }
{
    vs.ranges[row as usize].end = 0;
}

/// What is left of a bundle's ranges, and the row of the last one.
#[derive(Clone, Copy)]
struct Chain {
    at: Link,
    last: u32,
}

/// Appends the ranges of two chains to `a`, in order of their starts. Each turn takes a row, and
/// the last turn ends the walk, so no chain outlasts the count. Once a chain has ended, the rest of
/// the other stays as it is linked.
fn interleave(vs: &mut VRegs, a: VReg, first: Chain, second: Chain, far: Link)
    requires {
        Ranged vs.old
        × (a.id < vs.old.count)
        × Linked vs.old.nranges far
        × ChainOk vs.old.nranges first
        × ChainOk vs.old.nranges second
    }
    ensures { Ranged vs.new × Same vs.old vs.new }
{
    let mut early = first;
    let mut late = second;
    let mut in_first = true;
    let mut left = vs.nranges + 1;
    while left > 0 {
        left -= 1;
        if starts_before(vs, late.at, early.at) {
            let other = early;
            early = late;
            late = other;
            in_first = !in_first;
        }
        match early.at {
            Link::To { row } => {
                early.at = vs.ranges[row as usize].next;
                if !append(vs, a, row) {
                    mark_left(vs, row);
                    continue;
                }
                if let Link::End = late.at {
                    vs.lasts[a.id as usize] = early.last;
                    return;
                }
                if in_first {
                    early.at = pass_to(vs, a, early.at, late.at, far);
                }
            }
            Link::End => break,
        }
    }
    vs.ranges[vs.lasts[a.id as usize] as usize].next = Link::End;
}

/// The rows from `at` to `far` are linked already, so they stay if the other chain comes after.
/// Gives what is left of their chain.
fn pass_to(vs: &mut VRegs, a: VReg, at: Link, other: Link, far: Link) -> Link
    requires {
        Ranged vs.old
        × (a.id < vs.old.count)
        × Linked vs.old.nranges at
        × Linked vs.old.nranges other
        × Linked vs.old.nranges far
    }
    ensures { Ranged vs.new × Same vs.old vs.new × Linked vs.new.nranges result }
{
    let Link::To { row } = far else {
        return at;
    };
    if !starts_before(vs, at, far) || starts_before(vs, other, far) {
        return at;
    }
    vs.lasts[a.id as usize] = row;
    vs.ranges[row as usize].next
}

/// Merges the ranges of `b` into those of `a` after `near`, which starts no later.
fn merge(vs: &mut VRegs, a: VReg, at: Places, b: VReg)
    requires {
        Ranged vs.old
        × (a.id < vs.old.count)
        × Linked vs.old.nranges at.near
        × Linked vs.old.nranges at.far
        × (b.id < vs.old.count)
    }
    ensures { Ranged vs.new × Same vs.old vs.new }
{
    let mut early = Chain {
        at: at.near,
        last: vs.lasts[a.id as usize],
    };
    let late = Chain {
        at: vs.firsts[b.id as usize],
        last: vs.lasts[b.id as usize],
    };
    if let Link::To { row } = at.near {
        vs.lasts[a.id as usize] = row;
        early.at = vs.ranges[row as usize].next;
    }
    interleave(vs, a, early, late, at.far);
}

/// For each bundle, the range from which it was last compared with another. Moves mostly come in
/// the order of the code, so the next comparison starts near there.
#[derive(Drop)]
pub struct Cursors {
    pub rows: [Link; MAX_VREGS],
    /// The same for the other's last range, which may lie far from its first.
    pub far_rows: [Link; MAX_VREGS],
}

impl Cursors {
    fn reset(&mut self, vs: &VRegs)
        requires { Ranged vs.now }
        ensures { Placed vs.now self.new }
    {
        for id in 0..vs.count {
            self.rows[id as usize] = vs.firsts[id as usize];
            self.far_rows[id as usize] = vs.firsts[id as usize];
        }
    }

    /// Moves to the last range of the bundle that starts no later than `point`, or to its first.
    /// A bundle's ranges are disjoint, since ranges that overlap are joined only if the later one
    /// continues the bundle. So those before this one end by `point`.
    fn seek(&mut self, vs: &VRegs, b: VReg, point: u32) -> Link
        requires { Ranged vs.now × Placed vs.now self.old × (b.id < vs.now.count) }
        ensures { Placed vs.now self.new × Linked vs.now.nranges result }
    {
        let mut at = self.rows[b.id as usize];
        if !starts_by(vs, at, point) {
            at = vs.firsts[b.id as usize];
        }
        let found = last_by(vs, at, point);
        self.rows[b.id as usize] = found;
        found
    }

    /// It starts from `near` where its own row is too late or has left the chain.
    fn seek_far(&mut self, vs: &VRegs, b: VReg, near: Link, point: u32) -> Link
        requires {
            Ranged vs.now
            × Placed vs.now self.old
            × (b.id < vs.now.count)
            × Linked vs.now.nranges near
        }
        ensures { Placed vs.now self.new × Linked vs.now.nranges result }
    {
        let mut at = self.far_rows[b.id as usize];
        if !starts_by(vs, at, point) || starts_before(vs, at, near) || has_left(vs, at) {
            at = near;
        }
        let found = last_by(vs, at, point);
        self.far_rows[b.id as usize] = found;
        found
    }
}

fn has_left(vs: &VRegs, at: Link) -> bool
    requires { Ranged vs.now × Linked vs.now.nranges at }
{
    match at {
        Link::To { row } => vs.ranges[row as usize].end == 0,
        Link::End => false,
    }
}

fn starts_by(vs: &VRegs, at: Link, point: u32) -> bool
    requires { Ranged vs.now × Linked vs.now.nranges at }
{
    match at {
        Link::To { row } => vs.ranges[row as usize].start <= point,
        Link::End => false,
    }
}

/// Follows the chain while the next range starts no later than `point`.
fn last_by(vs: &VRegs, from: Link, point: u32) -> Link
    requires { Ranged vs.now × Linked vs.now.nranges from }
    ensures { Linked vs.now.nranges result }
{
    let mut at = from;
    let mut walk = vs.ranges_from(from);
    while let Some(range) = vs.next(&mut walk) {
        if !starts_by(vs, range.next, point) {
            break;
        }
        at = range.next;
    }
    at
}

/// Joins `b` to `a`, which starts first: chained where `a` ends before `b` starts, merged where
/// their ranges do not meet, and not at all otherwise.
fn unite(vs: &mut VRegs, cursors: &mut Cursors, a: VReg, b: VReg)
    requires {
        Ranged vs.old × (a.id < vs.old.count) × (b.id < vs.old.count) × Placed vs.old cursors.old
    }
    ensures { Ranged vs.new × Same vs.old vs.new × Placed vs.new cursors.new }
{
    let last = vs.lasts[a.id as usize] as usize;
    let Link::To { row } = vs.firsts[b.id as usize] else {
        return;
    };
    let start = vs.ranges[row as usize].start;
    if vs.ranges[last].end <= start {
        vs.ranges[last].next = Link::To { row };
        vs.lasts[a.id as usize] = vs.lasts[b.id as usize];
        vs.bundles[b.id as usize] = a;
        return;
    }
    let near = cursors.seek(vs, a, start);
    let last_start = vs.ranges[vs.lasts[b.id as usize] as usize].start;
    let far = cursors.seek_far(vs, a, near, last_start);
    let at = Places { near, far };
    if !interfere(vs, a, at, b) {
        vs.bundles[b.id as usize] = a;
        merge(vs, a, at, b);
    }
}

fn try_unite(vs: &mut VRegs, cursors: &mut Cursors, x: VReg, y: VReg)
    requires {
        Ranged vs.old × (x.id < vs.old.count) × (y.id < vs.old.count) × Placed vs.old cursors.old
    }
    ensures { Ranged vs.new × Same vs.old vs.new × Placed vs.new cursors.new }
{
    if starts_before(vs, vs.firsts[y.id as usize], vs.firsts[x.id as usize]) {
        unite(vs, cursors, y, x);
    } else {
        unite(vs, cursors, x, y);
    }
}

fn coalesce_move<O>(vs: &mut VRegs, cursors: &mut Cursors, inst: &Inst<O>)
    requires { Ranged vs.old × Placed vs.old cursors.old }
    ensures { Ranged vs.new × Same vs.old vs.new × Placed vs.new cursors.new }
{
    let Inst::Move { dst, src } = *inst else {
        return;
    };
    if let Kind::Virtual { vreg: to } = vs.kind_of(dst) {
        if let Kind::Virtual { vreg: from } = vs.kind_of(src) {
            let x = vs.root(to);
            let y = vs.root(from);
            if x.id != y.id {
                try_unite(vs, cursors, x, y);
            }
        }
    }
}

fn coalesce_block<O, C>(
    f: &Func<O, C>,
    order: &Order,
    vs: &mut VRegs,
    cursors: &mut Cursors,
    b: usize,
)
    requires {
        Shaped f.now
        × Numbered f.now order.now
        × Ranged vs.old
        × (b < f.now.nblocks)
        × Placed vs.old cursors.old
    }
    ensures { Ranged vs.new × Same vs.old vs.new × Placed vs.new cursors.new }
{
    let insts = rows::block(f, b).insts;
    for k in 0..insts.len {
        if !order.dead[(order.starts[b] + k) as usize] {
            coalesce_move(vs, cursors, rows::inst(f, (insts.first + k) as usize));
        }
    }
}

/// The order in which the blocks' moves are tried, as keys to sort.
#[derive(Drop)]
pub struct Turns {
    pub keys: [u64; BLOCKS],
}

impl Turns {
    /// The deepest loops come first, and at each depth the rare arms last, since a move that is
    /// joined early may keep another apart.
    fn fill<O, C>(&mut self, f: &Func<O, C>, regions: &Regions)
        requires { f.now.nblocks ≤ BLOCKS }
    {
        for b in 0..f.nblocks {
            let height = u8::MAX - regions.place(Label { id: b as u32 }).depth;
            self.keys[b] = height as u64 * BLOCKS as u64 + b as u64;
        }
        sort::sort(&mut self.keys[..f.nblocks]);
    }
}

/// A second round joins what the first made possible.
pub fn coalesce<O, C>(
    f: &Func<O, C>,
    order: &Order,
    regions: &Regions,
    turns: &mut Turns,
    cursors: &mut Cursors,
    vs: &mut VRegs,
)
    requires { Shaped f.now × Numbered f.now order.now × Ranged vs.old }
    ensures { Ranged vs.new × Same vs.old vs.new }
{
    turns.fill(f, regions);
    cursors.reset(vs);
    for k in 0..f.nblocks {
        let b = (turns.keys[k] % BLOCKS as u64) as usize;
        if b < f.nblocks {
            coalesce_block(f, order, vs, cursors, b);
        }
    }
    for b in 0..f.nblocks {
        coalesce_block(f, order, vs, cursors, b);
    }
    for id in 0..vs.count {
        vs.bundles[id as usize] = vs.root(VReg { id });
    }
}
