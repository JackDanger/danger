// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The tests that keep the ranges of a wide loop apart.

ghost { from Rattle.expand_theory.specs.Running use Begun };
ghost { from Rattle.lower_build.specs.Emits use Whole };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.Meaning use test as passes };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost {
  from Rattle.vector.specs.Turns.Apart use
    Behind, Kept, Paced, Parted, Stays, Told, all_of, first_of as first_of_, span_of
};
ghost { from Rattle.vector.specs.Sizes use Near, RangesSized };
ghost { from Rattle.vector_theory.specs.Guards use Gives, Guards };

use crate::ranges::{Range, Ranges, Trip, require};
use expand::emit::{bin, test};
use ids::Label;
use machine::Size;
use mid::{BinOp, Cond, Func, Reg, Test};
use mid_func::operand::{imm, reg};
use support::word;

/// This many turns of at most `MAX_STRIDE` bytes each cover less than the whole of memory.
const MAX_TURNS: u64 = 1 << 40;

/// Ends `block` with the tests that each range that is written spares the others, and returns
/// the open block in which they hold. `first` says that the turn's loads come before its stores, and
/// `most` how many turns the loop seems to take.
pub fn require_apart(
    r: &Ranges,
    out: &mut Func,
    block: Label,
    trip: Trip,
    first: bool,
    most: Option<u64>,
    head: Label,
) -> Label
    requires {
        Sized out.old
        × (block.id < BLOCKS)
        × Begun out.old block.id
        × (head.id < BLOCKS)
        × RangesSized r.now
        × (1 ≤ trip.turns)
        × (trip.turns ≤ 1024)
        × (Whole out.old → trip.all.id < out.old.nregs)
    }
    ensures {
        Sized out.new
        × (result.id < BLOCKS)
        × Begun out.new result.id
        × Guards out.old out.new block.id result.id head.id (Parted r.now trip first out.old.nregs)
    }
{
    let mut here = block;
    let k_end = r.len;
    let mut k = 0;
    while k < k_end {
        for n in 0..k {
            here = require_pair(out, here, r.all[k], r.all[n], trip, first, most, head);
        }
        k += 1;
    }
    here
}

fn require_pair(
    out: &mut Func,
    block: Label,
    a: Range,
    b: Range,
    trip: Trip,
    first: bool,
    most: Option<u64>,
    head: Label,
) -> Label
    requires {
        Sized out.old
        × (block.id < BLOCKS)
        × Begun out.old block.id
        × (head.id < BLOCKS)
        × Near a
        × Near b
        × (1 ≤ trip.turns)
        × (trip.turns ≤ 1024)
        × (Whole out.old → trip.all.id < out.old.nregs)
    }
    ensures {
        Sized out.new
        × (result.id < BLOCKS)
        × Begun out.new result.id
        × Guards out.old out.new block.id result.id head.id
            (λ area ρ ρ'. Told trip first out.old.nregs a b ρ)
    }
{
    if !a.stores && !b.stores {
        return block;
    }
    if a.stride != b.stride || a.against || b.against {
        return stay_apart(out, block, a, b, trip, head);
    }
    let holds = keep_paced(out, a, b, trip, first, most);
    require(out, block, holds, head)
}

/// Where loads come first, a range that is read alone need only stay ahead of the stores.
fn keep_paced(
    out: &mut Func,
    a: Range,
    b: Range,
    trip: Trip,
    first: bool,
    most: Option<u64>,
) -> Test
    requires {
        Sized out.old
        × Near a
        × Near b
        × (a.stride ≡ b.stride)
        × (1 ≤ trip.turns)
        × (trip.turns ≤ 1024)
    }
    ensures {
        Sized out.new
        × Gives out.old out.new (λ area ρ ρ'. passes ρ' result ≡ true → Paced first trip a b ρ)
    }
{
    if first && !b.stores {
        keep_behind(out, a, b, trip, most)
    } else if first && !a.stores {
        keep_behind(out, b, a, trip, most)
    } else {
        keep_apart(out, a, b, trip.turns)
    }
}

/// Ranges that move alike keep their distance, so it is enough for the turns that run together.
fn keep_apart(out: &mut Func, a: Range, b: Range, turns: u32) -> Test
    requires {
        Sized out.old × Near a × Near b × (a.stride ≡ b.stride) × (1 ≤ turns) × (turns ≤ 1024)
    }
    ensures {
        Sized out.new
        × Gives out.old out.new (λ area ρ ρ'. passes ρ' result ≡ true → Kept turns a b ρ)
    }
{
    let reach = ((turns - 1) as u64 * a.stride) as i64;
    let gap = bin(out, BinOp::Sub, Size::S64, a.start, reg(b.start));
    let shift = word::unsigned(a.past + reach - b.from - 1);
    let moved = bin(out, BinOp::Add, Size::S64, gap, imm(shift));
    let both = a.past - a.from + b.past - b.from + 2 * reach - 1;
    test(Cond::Uge, moved, imm(word::unsigned(both)))
}

/// A load that takes part of so recent a store waits until that is written.
const RECENT: u64 = 160;

/// How much further the loads stay from the stores. No load gets past the bytes of the last turn.
fn slack(trip: Trip, stride: u64, most: Option<u64>) -> u64 {
    match most {
        _ if trip.way != 1 => 0,
        Some(turns) => {
            let later = turns.saturating_sub(trip.turns as u64);
            RECENT.min(later.saturating_mul(stride))
        }
        None => RECENT,
    }
}

/// No store to `a` meets a later turn's load from `b`. A load lies `stride` to `reach` ahead of the
/// store, or that far behind it if the ranges come down, so their distance keeps out of that span.
fn keep_behind(out: &mut Func, a: Range, b: Range, trip: Trip, most: Option<u64>) -> Test
    requires {
        Sized out.old
        × Near a
        × Near b
        × (a.stride ≡ b.stride)
        × (1 ≤ trip.turns)
        × (trip.turns ≤ 1024)
    }
    ensures {
        Sized out.new
        × Gives out.old out.new (λ area ρ ρ'. passes ρ' result ≡ true → Behind trip a b ρ)
    }
{
    let stride = a.stride as i64;
    let reach = ((trip.turns - 1) as u64 * a.stride) as i64;
    let near = if trip.way == 1 { stride } else { -reach };
    let gap = bin(out, BinOp::Sub, Size::S64, a.start, reg(b.start));
    let shift = word::unsigned(a.past - near - b.from - 1);
    let moved = bin(out, BinOp::Add, Size::S64, gap, imm(shift));
    let both = a.past - a.from + b.past - b.from + reach - stride - 1;
    let least = word::unsigned(both).saturating_add(slack(trip, a.stride, most));
    test(Cond::Uge, moved, imm(least))
}

/// The lowest address of the range over the whole trip, and its length: it reaches `all - 1`
/// strides from the first turn, and takes in what that turn touches.
#[derive(Drop)]
struct Spanning {
    first: Reg,
    len: Reg,
}

fn span(out: &mut Func, a: Range, trip: Trip) -> Spanning
    requires { Sized out.old × Near a }
    ensures {
        Sized out.new
        × (Whole out.new → (result.first.id < out.new.nregs) × (result.len.id < out.new.nregs))
        × Gives out.old out.new (λ area ρ ρ'.
          a.start.id < out.old.nregs
          → 1 ≤ all_of trip ρ
          → all_of trip ρ ≤ 2 ^ 40
          → (ρ' result.first.id ≡ first_of_ trip a ρ) × (ρ' result.len.id ≡ span_of trip a ρ))
    }
{
    let fewer = bin(out, BinOp::Sub, Size::S64, trip.all, imm(1));
    let reach = bin(out, BinOp::Mul, Size::S64, fewer, imm(a.stride));
    let from = imm(word::unsigned(a.from));
    let mut first = bin(out, BinOp::Add, Size::S64, a.start, from);
    if a.heading(trip.way) != 1 {
        first = bin(out, BinOp::Sub, Size::S64, first, reg(reach));
    }
    let own = imm(word::unsigned(a.past - a.from));
    let len = bin(out, BinOp::Add, Size::S64, reach, own);
    Spanning { first, len }
}

pub fn stay_apart(
    out: &mut Func,
    block: Label,
    a: Range,
    b: Range,
    trip: Trip,
    head: Label,
) -> Label
    requires {
        Sized out.old
        × (block.id < BLOCKS)
        × Begun out.old block.id
        × (head.id < BLOCKS)
        × Near a
        × Near b
        × (Whole out.old → trip.all.id < out.old.nregs)
    }
    ensures {
        Sized out.new
        × (result.id < BLOCKS)
        × Begun out.new result.id
        × Guards out.old out.new block.id result.id head.id (λ area ρ ρ'.
          a.start.id < out.old.nregs → b.start.id < out.old.nregs → Stays trip a b ρ)
    }
{
    let few = test(Cond::Ule, trip.all, imm(MAX_TURNS));
    let here = require(out, block, few, head);
    let x = span(out, a, trip);
    let y = span(out, b, trip);
    let up = bin(out, BinOp::Sub, Size::S64, y.first, reg(x.first));
    let next = require(out, here, test(Cond::Uge, up, reg(x.len)), head);
    let down = bin(out, BinOp::Sub, Size::S64, x.first, reg(y.first));
    require(out, next, test(Cond::Uge, down, reg(y.len)), head)
}
