// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Two floats of 32 bits that go into one word. Where like operations made them, the word comes
//! from one line on lanes, and so on down to words that hold both operands, loads that lie side by
//! side, or one float that both read.

ghost { from Rattle.mid.types use Operand };
ghost {
  from Rattle.simplify.specs.Rules.Packing use
    HolderIs, LowOp, Packed, PairOk, PlaceOf, SavingIs, SideBySide, TwinsOf, counting, lefts,
    packing, rights, twin_levels
};
ghost { from Rattle.simplify.specs.Walk.Told use Live, WalkOk, out_of };
ghost { from Rattle.stack.specs.Machine use lifted };

use crate::walk::lanes::choosing::masks::defined;
use crate::walk::lanes::floats::relaned::{cleared, single, word_with};
use crate::walk::lanes::picks::loaded;
use crate::walk::lanes::{Line, numbered};
use crate::walk::memory::address::offset_addr;
use crate::walk::memory::{address, load_at};
use crate::walk::state::{Dest, Walk};
use crate::walk::tables::value_table::OnFloats;
use crate::walk::tables::values::def;
use ids::Class;
use machine::{Float, Width};
use mid::{Addr, FloatOp, Inst, LaneOp, Operand, Reg};
use mid_func::lanes;
use mid_func::operand::{reg, same, same_addr};
use shallow::{FixedStack, Nested};
use stack::Step;

/// How many operations down the two floats are followed.
const MAX_DEPTH: u32 = 6;

const FRAMES: usize = MAX_DEPTH as usize;

/// What a pick of two words costs: it is one line here, and two instructions on x86-64.
const PICK_COST: i32 = 2;

/// The address from which the register was loaded, if memory still holds that float.
fn place_of(w: &Walk, x: Reg) -> Option<Addr>
    requires { WalkOk w.now × Live (out_of w.now) (Operand.Reg x) }
    ensures { PlaceOf w.now x result }
{
    let Inst::Load { addr, .. } = def(w.out, &w.t.values, reg(x)) else {
        return None;
    };
    if same(loaded(w, Class::Float, Width::W32, addr)?, reg(x)) {
        Some(addr)
    } else {
        None
    }
}

/// The address of the word of which the two are the halves.
fn side_by_side(w: &Walk, low: Reg, high: Reg) -> Option<Addr>
    requires {
        WalkOk w.now
        × Live (out_of w.now) (Operand.Reg low)
        × Live (out_of w.now) (Operand.Reg high)
    }
    ensures { SideBySide w.now low high result }
{
    let at = place_of(w, low)?;
    let address::Step::To { addr } = offset_addr(at.base, at.index, at.disp, 4) else {
        return None;
    };
    if same_addr(addr, place_of(w, high)?) {
        Some(at)
    } else {
        None
    }
}

/// The word that has both as its lanes already.
fn holder(w: &Walk, low: Reg, high: Reg) -> Option<Operand>
    requires {
        WalkOk w.now
        × Live (out_of w.now) (Operand.Reg low)
        × Live (out_of w.now) (Operand.Reg high)
    }
    ensures { HolderIs w.now low high result }
{
    let word = word_with(w, high, 1)?;
    if same(word, reg(low)) || same(word, word_with(w, low, 0)?) {
        Some(word)
    } else {
        None
    }
}

/// The operation that gave the low lane, as a line of its own or as one on lanes.
fn low_of(w: &Walk, x: Reg) -> Option<OnFloats>
    requires { WalkOk w.now × Live (out_of w.now) (Operand.Reg x) }
    ensures { LowOp w.now x result }
{
    if let Some(of) = single(w, reg(x)) {
        return Some(of);
    }
    let line = defined(w, cleared::with_low_lane(w, reg(x)))?;
    let LaneOp::Float { op } = line.op else {
        return None;
    };
    let (Operand::Reg { reg: lhs }, Operand::Reg { reg: rhs }) = (line.lhs, line.rhs) else {
        return None;
    };
    if line.w == Width::W32 {
        let f = Float::F32;
        Some(OnFloats { op, f, lhs, rhs })
    } else {
        None
    }
}

/// Two operations of one kind.
#[derive(Clone, Copy)]
struct Twins {
    low: OnFloats,
    high: OnFloats,
}

fn twins_of(w: &Walk, low: Reg, high: Reg) -> Option<Twins>
    requires {
        WalkOk w.now
        × Live (out_of w.now) (Operand.Reg low)
        × Live (out_of w.now) (Operand.Reg high)
    }
    ensures { TwinsOf w.now low high result }
{
    let (a, b) = (low_of(w, low)?, low_of(w, high)?);
    let op = LaneOp::Float { op: a.op };
    if lanes::same_float(a.op, b.op) && lanes::has(&w.t.lanes, op, Width::W32) {
        Some(Twins { low: a, high: b })
    } else {
        None
    }
}

/// Two floats for one word, and how many operations down to follow them.
#[derive(Clone, Copy)]
struct Pair {
    low: Reg,
    high: Reg,
    depth: u32,
}

/// The left operands of the twins, and the right ones.
fn operands(t: Twins, depth: u32) -> (Pair, Pair)
    ensures { result ≡ (lefts t depth, rights t depth) }
{
    let (low, high) = (t.low.lhs, t.high.lhs);
    let left = Pair { low, high, depth };
    let (low, high) = (t.low.rhs, t.high.rhs);
    (left, Pair { low, high, depth })
}

/// Twins that wait for what one pair of operands gives.
#[derive(Clone, Copy)]
enum Waiting<T> {
    ForLeft { op: FloatOp, right: Pair },
    ForRight { op: FloatOp, left: T },
}

#[derive(Clone, Copy)]
struct Savings<'a, 'b> {
    w: &'a Walk<'b>,
}

impl Nested<Pair> for Savings<'_, '_> {
    type Frame = Waiting<i32>;

    type Value = i32;

    ghost contract = { lifted counting };

    ghost levels = { twin_levels };

    fn start(&mut self, task: Pair) -> Step<Pair, Waiting<i32>, i32> {
        let Pair { low, high, depth } = task;
        if holder(self.w, low, high).is_some() || side_by_side(self.w, low, high).is_some() {
            return Step::Done(1);
        }
        if low.id == high.id {
            return Step::Done(0);
        }
        if depth == 0 {
            return Step::Done(-PICK_COST);
        }
        let Some(t) = twins_of(self.w, low, high) else {
            return Step::Done(-PICK_COST);
        };
        let (left, right) = operands(t, depth - 1);
        Step::Call(
            left,
            Waiting::ForLeft {
                op: t.low.op,
                right,
            },
        )
    }

    fn resume(&mut self, frame: Waiting<i32>, value: i32) -> Step<Pair, Waiting<i32>, i32> {
        match frame {
            Waiting::ForLeft { op, right } => {
                Step::Call(right, Waiting::ForRight { op, left: value })
            }
            Waiting::ForRight { left, .. } => Step::Done((1 + left + value).max(-PICK_COST)),
        }
    }
}

/// About how many lines the word saves against the two floats. At worst it costs a pick.
fn saving(w: &Walk, pair: Pair) -> i32
    requires { PairOk w.now pair }
    ensures { SavingIs pair.depth result }
{
    shallow::run(&mut Savings { w }, pair, FixedStack::<_, FRAMES>::new())
}

fn picked(w: &mut Walk, low: Reg, high: Reg) -> Operand
    requires {
        WalkOk w.old
        × Live (out_of w.old) (Operand.Reg low)
        × Live (out_of w.old) (Operand.Reg high)
    }
    ensures { Packed w.old w.new low high result }
{
    let line = Line {
        op: LaneOp::Pick {
            low: 0,
            high: if low.id == high.id { 0 } else { 2 },
        },
        w: Width::W32,
        lhs: reg(low),
        rhs: reg(high),
    };
    numbered(w, Dest::Fresh, line)
}

type Next = Step<Pair, Waiting<Operand>, Operand>;

impl Nested<Pair> for Walk<'_> {
    type Frame = Waiting<Operand>;

    type Value = Operand;

    ghost contract = { lifted packing };

    ghost levels = { twin_levels };

    fn start(&mut self, task: Pair) -> Next {
        let Pair { low, high, depth } = task;
        if let Some(found) = holder(self, low, high) {
            return Step::Done(found);
        }
        if let Some(at) = side_by_side(self, low, high) {
            return Step::Done(load_at(self, Dest::Fresh, Class::Float, Width::W64, at));
        }
        if depth == 0 || low.id == high.id || saving(self, task) <= -PICK_COST {
            return Step::Done(picked(self, low, high));
        }
        let Some(t) = twins_of(self, low, high) else {
            return Step::Done(picked(self, low, high));
        };
        let (left, right) = operands(t, depth - 1);
        Step::Call(
            left,
            Waiting::ForLeft {
                op: t.low.op,
                right,
            },
        )
    }

    fn resume(&mut self, frame: Waiting<Operand>, value: Operand) -> Next {
        match frame {
            Waiting::ForLeft { op, right } => {
                Step::Call(right, Waiting::ForRight { op, left: value })
            }
            Waiting::ForRight { op, left } => {
                let line = Line {
                    op: LaneOp::Float { op },
                    w: Width::W32,
                    lhs: left,
                    rhs: value,
                };
                Step::Done(numbered(self, Dest::Fresh, line))
            }
        }
    }
}

/// A word whose lanes are the low lanes of the two registers.
pub fn word(w: &mut Walk, low: Reg, high: Reg) -> Operand
    requires {
        WalkOk w.old
        × Live (out_of w.old) (Operand.Reg low)
        × Live (out_of w.old) (Operand.Reg high)
    }
    ensures { Packed w.old w.new low high result }
{
    let depth = MAX_DEPTH;
    shallow::run(w, Pair { low, high, depth }, FixedStack::<_, FRAMES>::new())
}
