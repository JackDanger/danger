// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Moves code to the end, where a jump only goes over it: what is seldom run, and what no run
//! falls into.
//!
//! A stretch is the code between two jumps, with the second of them. The first starts the
//! function, and the last has no jump.

ghost { from Prim.Native.Nat use suc };
ghost { from Rattle.flat.specs.Internal.Writing.Finished use jump_in, point_in, resumes };
ghost { from Rattle.flat.specs.Internal.Writing.Ordered use AreTables };
ghost {
  from Rattle.flat.specs.Internal.Writing.Outlined use
    AreChosen, AreTargets, HasStarts, IsLaid, MayMove, bytes_before, bytes_on, jumps_before,
    jumps_on, moved_from, references_on, turns
};
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from native.List use set };

use crate::encode::finish::NO_JUMP;
use crate::encode::{ALWAYS, Jump, Point, Reference};
use crate::table::Table;

#[derive(Drop)]
pub struct Outline {
    pub bytes: Vec<u8>,
    /// Each has its old number for a label.
    pub jumps: Table<Jump>,
    /// Where each of them goes.
    pub targets: Table<Point>,
    pub references: Table<Reference>,
    /// The stretches to move, if they can be.
    wanted: Table<u32>,
    are_moved: Table<bool>,
    /// Where each stretch starts now.
    starts: Table<Point>,
}

impl Outline {
    pub fn new() -> Outline {
        Outline {
            bytes: Vec::new(),
            jumps: Table::new(),
            targets: Table::new(),
            references: Table::new(),
            wanted: Table::new(),
            are_moved: Table::new(),
            starts: Table::new(),
        }
    }

    /// `rare` has the numbers of the stretches that are seldom run.
    pub fn lay(
        &mut self,
        bytes: &[u8],
        jumps: &Table<Jump>,
        labels: &Table<Point>,
        references: &Table<Reference>,
        rare: &Table<u32>,
    )
        requires { AreTables (length bytes.now) jumps.now labels.now references.now }
        ensures { IsLaid bytes.now jumps.now labels.now references.now self.new }
    {
        want(&mut self.wanted, jumps, labels, rare);
        let wanted = &self.wanted;
        choose(
            &mut self.are_moved,
            bytes,
            jumps,
            labels,
            references,
            wanted,
        );
        self.bytes.clear();
        self.jumps.clear();
        self.references.clear();
        self.starts
            .fill(jumps.len() + 1, Point { bytes: 0, jumps: 0 });
        self.copy(bytes, jumps, labels, references, false);
        self.refer(bytes, jumps, labels, references, false);
        self.copy(bytes, jumps, labels, references, true);
        self.refer(bytes, jumps, labels, references, true);
        self.aim(bytes, jumps, labels, references);
    }

    /// The stretches that move, or those that stay.
    fn copy(
        &mut self,
        bytes: &[u8],
        jumps: &Table<Jump>,
        _labels: &Table<Point>,
        _references: &Table<Reference>,
        side: bool,
    )
        requires given {
            AreTables (length bytes.now) jumps.now _labels.now _references.now
            × AreChosen jumps.now _labels.now self.old.are_moved
        }
        requires begun {
            (self.old.bytes ≡ bytes_before bytes.now jumps.now self.old.are_moved side)
            × (self.old.jumps ≡ jumps_before bytes.now jumps.now self.old.are_moved side)
            × HasStarts bytes.now jumps.now self.old.are_moved self.old.starts side 0
        }
        ensures same {
            (self.new.are_moved ≡ self.old.are_moved) × (self.new.references ≡ self.old.references)
        }
        ensures bytes {
            self.new.bytes ≡ self.old.bytes
              ++ bytes_on bytes.now jumps.now self.old.are_moved side
                  (length jumps.now)
                  (length bytes.now)
        }
        ensures jumps {
            self.new.jumps ≡ self.old.jumps
              ++ jumps_on bytes.now jumps.now self.old.are_moved side (length jumps.now)
        }
        ensures starts {
            HasStarts bytes.now jumps.now self.old.are_moved self.new.starts side
              (suc (length jumps.now))
        }
    {
        let mut done = 0;
        for index in 0..jumps.len() {
            let jump = jumps.item(index);
            if self.are_moved.item(index) == side {
                begin(&mut self.starts, index, &self.bytes, &self.jumps);
                self.bytes.extend_from_slice(&bytes[done..jump.bytes]);
                self.jumps.push(Jump {
                    bytes: self.bytes.len(),
                    label: index,
                    condition: condition(&self.are_moved, jump, index),
                    before: 0,
                });
            }
            done = jump.bytes;
        }
        if !side {
            begin(&mut self.starts, jumps.len(), &self.bytes, &self.jumps);
            self.bytes.extend_from_slice(&bytes[done..bytes.len()]);
        }
    }

    fn refer(
        &mut self,
        _bytes: &[u8],
        jumps: &Table<Jump>,
        _labels: &Table<Point>,
        references: &Table<Reference>,
        side: bool,
    )
        requires given {
            AreTables (length _bytes.now) jumps.now _labels.now references.now
            × AreChosen jumps.now _labels.now self.old.are_moved
        }
        requires starts {
            HasStarts _bytes.now jumps.now self.old.are_moved self.old.starts side
              (suc (length jumps.now))
        }
        ensures same { self.new ≡ record self.old { references = self.new.references } }
        ensures references {
            self.new.references ≡ self.old.references
              ++ references_on _bytes.now jumps.now self.old.are_moved side references.now
        }
    {
        for index in 0..references.len() {
            let it = references.item(index);
            if self.are_moved.item(it.start.jumps) == side {
                let start = moved(&self.starts, jumps, it.start);
                self.references.push(Reference { start, ..it });
            }
        }
    }

    fn aim(
        &mut self,
        _bytes: &[u8],
        jumps: &Table<Jump>,
        labels: &Table<Point>,
        _references: &Table<Reference>,
    )
        requires given {
            AreTables (length _bytes.now) jumps.now labels.now _references.now
            × AreChosen jumps.now labels.now self.old.are_moved
        }
        requires starts {
            HasStarts _bytes.now jumps.now self.old.are_moved self.old.starts true
              (suc (length jumps.now))
        }
        ensures same { self.new ≡ record self.old { targets = self.new.targets } }
        ensures targets {
            AreTargets _bytes.now jumps.now self.old.are_moved labels.now self.new.targets
              (length jumps.now)
        }
    {
        self.targets.clear();
        for index in 0..jumps.len() {
            let jump = jumps.item(index);
            let target = if turns(&self.are_moved, jump, index) {
                self.starts.item(index + 1)
            } else {
                moved(&self.starts, jumps, labels.item(jump.label))
            };
            self.targets.push(target);
        }
    }
}

#[inline(always)]
fn begin(starts: &mut Table<Point>, stretch: u32, bytes: &Vec<u8>, jumps: &Table<Jump>)
    requires { stretch < length starts.old }
    ensures {
        starts.new ≡ set starts.old stretch
          (record { bytes = length bytes.now; jumps = length jumps.now })
    }
{
    let here = Point {
        bytes: bytes.len(),
        jumps: jumps.len(),
    };
    starts.put(stretch, here);
}

/// No run falls into a stretch after a plain jump, so moving it only saves that jump. One that
/// goes on to such a stretch follows it.
fn want(wanted: &mut Table<u32>, jumps: &Table<Jump>, labels: &Table<Point>, rare: &Table<u32>) {
    wanted.clear();
    for index in 0..rare.len() {
        wanted.push(rare.item(index));
    }
    for stretch in 1..jumps.len() {
        let next = target(jumps, labels, stretch);
        if is_skipped(jumps, labels, stretch) || next > stretch && is_skipped(jumps, labels, next) {
            wanted.push(stretch);
        }
    }
}

#[inline(always)]
fn target(jumps: &Table<Jump>, labels: &Table<Point>, index: u32) -> u32 {
    let label = jumps.item_if_any(index, NO_JUMP).label;
    labels
        .item_if_any(label, Point { bytes: 0, jumps: 0 })
        .jumps
}

#[inline(always)]
fn is_skipped(jumps: &Table<Jump>, labels: &Table<Point>, stretch: u32) -> bool {
    let over = stretch.wrapping_sub(1);
    jumps.item_if_any(over, NO_JUMP).condition == ALWAYS
        && jumps.item_if_any(stretch, NO_JUMP).condition == ALWAYS
        && target(jumps, labels, over) == stretch.wrapping_add(1)
}

fn choose(
    are_moved: &mut Table<bool>,
    _bytes: &[u8],
    jumps: &Table<Jump>,
    labels: &Table<Point>,
    _references: &Table<Reference>,
    rare: &Table<u32>,
)
    requires { AreTables (length _bytes.now) jumps.now labels.now _references.now }
    ensures { AreChosen jumps.now labels.now are_moved.new }
{
    let count = jumps.len();
    are_moved.fill(count + 1, false);
    for index in 0..rare.len() {
        let stretch = rare.item(index);
        if may_move(are_moved, jumps, labels, stretch) {
            are_moved.put(stretch, true);
        }
    }
    for index in 0..count {
        let to = labels.item(jumps.item(index).label).jumps;
        if to <= index {
            are_moved.put(to, false);
        }
    }
}

/// The jump before it goes to what follows it, and both of its neighbors stay.
#[inline(always)]
fn may_move(
    are_moved: &Table<bool>,
    jumps: &Table<Jump>,
    labels: &Table<Point>,
    stretch: u32,
) -> bool
    requires sizes { (length are_moved.now ≡ suc (length jumps.now)) × (length jumps.now < 2 ^ 31) }
    requires label {
        (0 < stretch) × (stretch < length jumps.now)
        → (jump_in jumps.now (stretch - 1)).label < length labels.now
    }
    ensures { IsTrue result → MayMove jumps.now labels.now are_moved.now stretch }
{
    if stretch == 0 || stretch >= jumps.len() {
        return false;
    }
    let (over, last) = (jumps.item(stretch - 1), jumps.item(stretch));
    let to = labels.item(over.label);
    over.condition <= ALWAYS
        && last.condition == ALWAYS
        && to.bytes == last.bytes
        && to.jumps == stretch + 1
        && !are_moved.item(stretch - 1)
        && !are_moved.item(stretch + 1)
}

/// It is a branch over a stretch that moves, so it now goes there.
#[inline(always)]
fn turns(are_moved: &Table<bool>, jump: Jump, index: u32) -> bool
    requires { (index + 1 < length are_moved.now) × (index < 2 ^ 31) }
    ensures { result ≡ turns are_moved.now jump index }
{
    jump.condition < ALWAYS && are_moved.item(index + 1)
}

#[inline(always)]
fn condition(are_moved: &Table<bool>, jump: Jump, index: u32) -> u8
    requires { (index + 1 < length are_moved.now) × (index < 2 ^ 31) }
    ensures {
        result ≡ cond (turns are_moved.now jump index) (bit_xor jump.condition 1) jump.condition
    }
{
    if turns(are_moved, jump, index) {
        jump.condition ^ 1
    } else {
        jump.condition
    }
}

#[inline(always)]
fn moved(starts: &Table<Point>, jumps: &Table<Jump>, point: Point) -> Point
    requires inside { (point.jumps < length starts.now) × (point.jumps ≤ length jumps.now) }
    requires bytes {
        (resumes jumps.now point.jumps ≤ point.bytes)
        × ((point_in starts.now point.jumps).bytes + point.bytes < 2 ^ 32)
    }
    ensures {
        result ≡ moved_from (point_in starts.now point.jumps) (resumes jumps.now point.jumps) point
    }
{
    let (start, old) = (starts.item(point.jumps), resumes(jumps, point.jumps));
    Point {
        bytes: start.bytes + (point.bytes - old),
        jumps: start.jumps,
    }
}

#[inline(always)]
fn resumes(jumps: &Table<Jump>, count: u32) -> usize
    requires { count ≤ length jumps.now }
    ensures { result ≡ resumes jumps.now count }
{
    if count == 0 {
        0
    } else {
        jumps.item(count - 1).bytes
    }
}
