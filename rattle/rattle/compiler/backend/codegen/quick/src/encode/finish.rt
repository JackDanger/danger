// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Gives each jump its shortest form that is sure to reach, and puts it in the code.

ghost {
  from Rattle.flat.specs.Internal.Writing.Finished use
    AreSized, AreTotaled, IsEnough, before_of, jump_bytes, offset_of, relocation_of, woven
};
ghost {
  from Rattle.flat.specs.Internal.Writing.Ordered use
    AreAimed, AreInOrder, AreNear, FollowAtMost, HaveOffsets, IsBeside
};
ghost { from std.List use map };

use crate::encode::{ALWAYS, ENTRY, Jump, Point, Reference, push_four};
use crate::table::Table;
use flat_ir::{byte, low};
use object::{Relocation, Symbol};

pub const NO_JUMP: Jump = Jump {
    bytes: 0,
    label: 0,
    condition: 0,
    before: 0,
};

/// Sets `before` in the entry after each of these jumps.
pub fn size_jumps(jumps: &mut Table<Jump>, labels: &Table<Point>, count: u32)
    requires inside { count < length jumps.old }
    requires few { 6 * count < 2 ^ 31 }
    requires starts { before_of jumps.old 0 ≡ 0 }
    requires near { AreNear jumps.old labels.now count }
    ensures { AreSized labels.now jumps.old jumps.new count }
{
    for index in 0..count {
        let jump = jumps.item(index);
        let size = size_of(jumps, jump, index, labels.item(jump.label));
        jumps.item_mut(index + 1).before = jump.before + size;
    }
}

/// Going forward, the jumps between are taken to be long.
#[inline(always)]
fn size_of(jumps: &Table<Jump>, jump: Jump, index: u32, to: Point) -> u32
    requires inside { index < length jumps.now }
    requires beside { IsBeside jump index to }
    requires sizes { (jump.bytes < 2 ^ 31) × (to.bytes < 2 ^ 31) }
    requires grown { to.jumps ≤ index → before_of jumps.now to.jumps ≤ jump.before }
    ensures { IsEnough jump index to (before_of jumps.now to.jumps) result }
{
    let distance = if to.jumps > index {
        to.bytes - jump.bytes + (to.jumps - index - 1) as usize * 6
    } else {
        jump.bytes - to.bytes + (jump.before - jumps.item(to.jumps).before) as usize + 1
    };
    if jump.condition == ENTRY {
        5
    } else if distance == 0 {
        0
    } else if distance < 128 {
        2
    } else if jump.condition == ALWAYS {
        5
    } else {
        6
    }
}

pub fn weave(
    out: &mut Vec<u8>,
    bytes: &[u8],
    jumps: &Table<Jump>,
    labels: &Table<Point>,
    count: u32,
)
    requires sizes { (count < length jumps.now) × (length bytes.now < 2 ^ 31) }
    requires ordered { AreInOrder jumps.now count (length bytes.now) (length labels.now) }
    requires follow { FollowAtMost labels.now count }
    requires aimed { AreAimed jumps.now labels.now count (length bytes.now) }
    requires totaled { AreTotaled jumps.now count }
    ensures { out.new ≡ woven bytes.now jumps.now labels.now count (length bytes.now) }
{
    out.clear();
    let mut done = 0;
    for index in 0..count {
        let jump = jumps.item(index);
        let after = jumps.item(index + 1).before;
        out.extend_from_slice(&bytes[done..jump.bytes]);
        done = jump.bytes;

        let target = offset(jumps, labels.item(jump.label));
        push_jump(
            out,
            after - jump.before,
            jump.condition,
            target.wrapping_sub(low(jump.bytes as u64) + after),
        );
    }
    out.extend_from_slice(&bytes[done..bytes.len()]);
}

#[inline(always)]
fn push_jump(out: &mut Vec<u8>, size: u32, condition: u8, distance: u32)
    requires { condition ≤ 17 }
    ensures { out.new ≡ out.old ++ jump_bytes size condition distance }
{
    if size == 2 {
        out.push(if condition == ALWAYS {
            0xEB
        } else {
            condition + 0x70
        });
        out.push(byte(distance));
    } else if size == 5 {
        out.push(0xE9);
        push_four(out, distance);
    } else if size != 0 {
        out.push(0x0F);
        out.push(condition + 0x80);
        push_four(out, distance);
    }
}

pub fn relocations(references: &Table<Reference>, jumps: &Table<Jump>) -> Vec<Relocation<Symbol>>
    requires { HaveOffsets references.now jumps.now }
    ensures { result ≡ map (relocation_of jumps.now) references.now }
{
    let mut out = Vec::with_capacity(references.len() as usize);
    for it in references.as_slice() {
        out.push(Relocation::new(offset(jumps, it.start), it.field, it.target));
    }
    out
}

#[inline(always)]
fn offset(jumps: &Table<Jump>, point: Point) -> u32
    requires inside { point.jumps < length jumps.now }
    requires sizes { (point.bytes < 2 ^ 31) × (before_of jumps.now point.jumps < 2 ^ 31) }
    ensures { result ≡ offset_of jumps.now point }
{
    low(point.bytes as u64) + jumps.item(point.jumps).before
}
