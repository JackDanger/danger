// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One more wide turn after a wide loop, which starts early enough to end with the loop. It runs
//! some turns again, which write the bytes that they wrote before, since no store meets a load.

ghost { from Rattle.expand_theory.specs.Running use Begun };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost { from Rattle.vector.specs.Turns.Apart use LoadsFirst };
ghost { from Rattle.vector.specs.Groups use Ready as IsReady, Steady, out_of };
ghost { from Rattle.vector.specs.Sizes use RangesSized, RolesSized };
ghost { from Rattle.vector.specs.View use InTable, len_of };
ghost {
  from Rattle.vector.specs.Wide use
    CloseTail, OpenTail, ReadsAt, TailNamed, TailOk, TailStart, Tailed, Turns, reach_of
};
ghost { from native.List use get_or };

use crate::Plan;
use crate::body::Body;
use crate::groups::{Emitter, Group};
use crate::ranges::{Trip, access};
use crate::sums::Held;
use crate::turn::{ROWS, Turn};
use crate::wide::gain::{loads_first, moves_once};
use crate::wide::{Try, Wide};
use expand::emit::{bin_to, branch, test};
use ids::Label;
use machine::Size;
use mid::{BinOp, Cond, Func, Inst, Term};
use mid_func::build;
use mid_func::operand::{imm, reg};

/// With fewer turns at once, the old loop takes those that are left as fast.
const MIN_TURNS: u32 = 8;

/// A longer turn costs too much code to write twice.
const MAX_ROWS: usize = 40;

/// Whether the row loads from a range to which a row stores.
fn is_in_place(f: &Func, t: &Turn, p: &Plan, row: usize) -> bool
    requires { InTable f.now t.now × RangesSized p.now.ranges × (row < len_of f.now t.now) }
    ensures { result ≡ false → ReadsAt f.now t.now p.now row }
{
    let Some(a) = access(t.row(f, row)) else {
        return false;
    };
    !a.stores && p.ranges.is_stored(row)
}

/// Whether a row loads from a range to which a row stores.
fn works_in_place(f: &Func, t: &Turn, p: &Plan) -> bool
    requires { InTable f.now t.now × RangesSized p.now.ranges }
    ensures { result ≡ false → (u : ℕ) → u < len_of f.now t.now → ReadsAt f.now t.now p.now u }
{
    for row in 0..t.len() {
        if is_in_place(f, t, p, row) {
            return true;
        }
    }
    false
}

/// Whether the loop may end by such a turn, and gains by it.
pub fn suits(f: &Func, t: &Turn, p: &Plan, turns: u32, way: u64) -> bool
    requires {
        InTable f.now t.now × RangesSized p.now.ranges × RolesSized p.now.roles × (turns ≤ 512)
    }
    ensures { result ≡ true → TailOk f.now t.now p.now turns way }
{
    if way != 1 || p.roles.nsums != 0 || turns < MIN_TURNS || t.len() > MAX_ROWS {
        return false;
    }
    if p.ranges.any_against() || works_in_place(f, t, p) || moves_once(f, t) {
        return false;
    }
    p.ranges.are_orderly(f, t, 2 * turns, way)
}

impl Wide {
    /// The turns whose ranges must lie apart: a last turn that starts early reaches back over
    /// another.
    pub fn reach(self, y: Try) -> Trip
        requires { Turns self.trip.turns }
        ensures { result ≡ reach_of self y }
    {
        if !self.has_tail {
            return self.trip;
        }
        Trip {
            all: y.all,
            turns: 2 * self.trip.turns,
            way: self.trip.way,
        }
    }
}

/// Whether the tests may count on the order of the rows: a last wide turn runs a turn after a later
/// one.
pub fn rows_keep_order(f: &Func, t: &Turn, w: Wide) -> bool
    requires { InTable f.now t.now }
    ensures { (result ≡ true → LoadsFirst f.now t.now) × (w.has_tail ≡ true → result ≡ false) }
{
    if w.has_tail {
        return false;
    }
    loads_first(f, t)
}

/// Names the blocks of a last wide turn, if the loop has one.
pub fn tail_labels(out: &mut Func, after: Label, has_tail: bool) -> (Label, Label)
    requires { Sized out.old × (after.id < BLOCKS) }
    ensures {
        Sized out.new
        × (result.0.id < BLOCKS)
        × (result.1.id < BLOCKS)
        × TailNamed out.old out.new after result.0 result.1 has_tail
        × (out.new.nregs ≡ out.old.nregs)
    }
{
    if !has_tail {
        return (after, after);
    }
    let tail = build::label(out);
    let join = build::label(out);
    (tail, join)
}

/// Ends the open block after the loop, which goes to the turn if turns are left. Starts the turn's
/// block and sets `done` so that the turn ends with the loop.
fn open_tail(e: &mut Emitter, w: Wide, y: Try)
    requires {
        IsReady e.old × (w.after.id < BLOCKS) × (w.tail.id < BLOCKS) × Begun (out_of e.old) w.after.id
    }
    ensures {
        Steady e.old e.new
        × OpenTail (out_of e.old) (out_of e.new) w y
        × Begun (out_of e.new) w.tail.id
    }
{
    let more = test(Cond::Ne, w.trip.all, reg(y.all));
    branch(e.out, w.after, more, w.tail, w.join);
    build::start(e.out, w.tail);
    let turns = imm(w.trip.turns as u64);
    bin_to(e.out, BinOp::Sub, Size::S64, w.done, y.all, turns);
}

/// Counts every turn, and starts the block after the turn.
fn close_tail(e: &mut Emitter, w: Wide, y: Try)
    requires {
        IsReady e.old × (w.tail.id < BLOCKS) × (w.join.id < BLOCKS) × Begun (out_of e.old) w.tail.id
    }
    ensures {
        Steady e.old e.new
        × CloseTail (out_of e.old) (out_of e.new) w y
        × Begun (out_of e.new) w.join.id
    }
{
    let all = Inst::Move {
        dst: w.trip.all,
        src: reg(y.all),
    };
    build::push(e.out, all);
    build::end(e.out, w.tail, Term::Jump { to: w.join });
    build::start(e.out, w.join);
}

/// No row has lanes yet.
fn blank() -> [Option<Group>; ROWS]
    ensures { (length result ≡ 512) × ((row : ℕ) → get_or result row Option.none ≡ Option.none) }
{
    [None; ROWS]
}

/// Writes the turn, if the loop ends with one. Where both ways meet, `w.trip.all` counts every
/// turn.
pub fn write(b: &mut Body, held: &Held, w: Wide, y: Try)
    requires { TailStart b.old held.now w y }
    ensures { Tailed b.old b.new held.now w y }
{
    if !w.has_tail {
        return;
    }
    open_tail(&mut b.e, w, y);
    b.groups = blank();
    b.waiting = None;
    b.sums = held.lanes;
    b.rows(held);
    close_tail(&mut b.e, w, y);
}
