// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether any lane passes a test. `vector` leaves an `Or` of the lanes' flags, folded by shifts;
//! the top bits of the tests' masks tell the same.

ghost { from Rattle.machine.types use Width };
ghost { from Rattle.mid.types use LaneOp, Operand, Test-Type as Test, VectorOp };
ghost { from Rattle.simplify.specs.Walk.Conditions use LiveTest };
ghost { from Rattle.simplify.specs.Walk.Told use Aimed, Live, WalkOk, out_of };
ghost {
  from Rattle.simplify.specs.Walk.Told.Flags use
    Across, FlagIs, FoldStep, FoldedTo, Joined as Joined_, MasksFor, MasksLive, MasksOfWord, NoneIs,
    Reading, UnitsIn, below, join_levels, join_op, masking
};
ghost { from Rattle.simplify.specs.Walk.Told.Tops use Asked, LineIn };
ghost { from Rattle.simplify.types use walk-state-Dest as Dest };
ghost { from Rattle.stack.specs.Machine use lifted };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::values::known;
use crate::walk::arith;
use crate::walk::lanes::Line;
use crate::walk::lanes::choosing::masks::{AND, AND_NOT, defined};
use crate::walk::lanes::choosing::tops;
use crate::walk::lanes::choosing::tops::{fresh, is_mask};
use crate::walk::lanes::widths::totals::moved_from;
use crate::walk::state::{Dest, Walk};
use machine::Width;
use mid::{BinOp, Cond, Inst, LaneOp, Operand, Test, VectorOp};
use mid_func::lanes;
use mid_func::operand::{imm, same};
use shallow::{FixedStack, Nested};
use stack::Step;
use support::word;

const TOPS: LaneOp = LaneOp::Vector { op: VectorOp::Tops };

const SHR: LaneOp = LaneOp::Vector { op: VectorOp::Shr };

const OR: LaneOp = LaneOp::Each { op: BinOp::Or };

const XOR: LaneOp = LaneOp::Each { op: BinOp::Xor };

/// Masks for two words of flags. A flag is 1 where its mask is set if `holds`, and else where it is
/// clear.
#[derive(Clone, Copy)]
struct Masks {
    low: Operand,
    high: Operand,
    holds: bool,
}

fn flip(m: Masks) -> Masks
    ensures { result ≡ record { low = m.low; high = m.high; holds = not m.holds } }
{
    Masks {
        low: m.low,
        high: m.high,
        holds: !m.holds,
    }
}

/// The line that joins two masks of flags that read them this way.
fn join_of(holds: bool) -> LaneOp
    ensures { result ≡ join_op holds }
{
    if holds { OR } else { AND }
}

/// The masks of the flags that are 1 where either is. Both must read their masks the same way.
fn either(w: &mut Walk, width: Width, x: Masks, y: Masks) -> Option<Masks>
    requires { WalkOk w.old × MasksLive (out_of w.old) x × MasksLive (out_of w.old) y }
    ensures { Joined_ w.old w.new width x y result }
{
    if x.holds != y.holds {
        return None;
    }
    let op = join_of(x.holds);
    let low = fresh(w, op, width, x.low, y.low);
    if same(x.low, x.high) && same(y.low, y.high) {
        return Some(Masks {
            low,
            high: low,
            holds: x.holds,
        });
    }
    let high = fresh(w, op, width, x.high, y.high);
    Some(Masks {
        low,
        high,
        holds: x.holds,
    })
}

/// Whether the word is known to hold 1 in each lane.
fn is_units(w: &Walk, a: Operand, width: Width) -> bool
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { T result → UnitsIn w.now a width }
{
    let k = w.t.values.known_of(a);
    k.is_exact() && k.lo == lanes::units(width)
}

/// Whether a line with units on the right leaves 1 where its left word is set, if it makes flags.
fn reading(op: LaneOp) -> Option<bool>
    ensures { Reading op result }
{
    if lanes::same(op, AND) {
        Some(true)
    } else if lanes::same(op, AND_NOT) {
        Some(false)
    } else {
        None
    }
}

/// Two words of flags whose masks are sought.
#[derive(Clone, Copy)]
struct Words {
    width: Width,
    low: Operand,
    high: Operand,
    depth: u32,
}

impl Words {
    fn below(self, low: Operand, high: Operand) -> Words
        requires { 0 < self.depth }
        ensures { result ≡ below self low high }
    {
        Words {
            low,
            high,
            depth: self.depth - 1,
            ..self
        }
    }
}

/// A line that waits for the masks of an operand.
#[derive(Clone, Copy)]
enum Waiting {
    OrForLeft { right: Words },
    OrForRight { width: Width, left: Masks },
    Xor,
}

type Next = Step<Words, Waiting, Option<Masks>>;

impl Nested<Words> for Walk<'_> {
    type Frame = Waiting;

    type Value = Option<Masks>;

    ghost contract = { lifted masking };

    ghost levels = { join_levels };

    fn start(&mut self, task: Words) -> Next {
        let Some(a) = defined(self, task.low) else {
            return Step::Done(None);
        };
        let Some(b) = defined(self, task.high) else {
            return Step::Done(None);
        };
        if task.depth == 0 || !lanes::same(a.op, b.op) {
            return Step::Done(None);
        }
        if lanes::same(a.op, OR) {
            let right = task.below(a.rhs, b.rhs);
            return Step::Call(task.below(a.lhs, b.lhs), Waiting::OrForLeft { right });
        }
        if !is_units(self, a.rhs, task.width) || !is_units(self, b.rhs, task.width) {
            return Step::Done(None);
        }
        if lanes::same(a.op, XOR) {
            return Step::Call(task.below(a.lhs, b.lhs), Waiting::Xor);
        }
        let Some(holds) = reading(a.op) else {
            return Step::Done(None);
        };
        if is_mask(self, a.lhs, task.width) && is_mask(self, b.lhs, task.width) {
            let (low, high) = (a.lhs, b.lhs);
            Step::Done(Some(Masks { low, high, holds }))
        } else {
            Step::Done(None)
        }
    }

    fn resume(&mut self, frame: Waiting, value: Option<Masks>) -> Next {
        let Some(found) = value else {
            return Step::Done(None);
        };
        match frame {
            Waiting::OrForLeft { right } => {
                let (width, left) = (right.width, found);
                Step::Call(right, Waiting::OrForRight { width, left })
            }
            Waiting::OrForRight { width, left } => Step::Done(either(self, width, left, found)),
            Waiting::Xor => Step::Done(Some(flip(found))),
        }
    }
}

/// How many lines deep the masks are sought.
const MAX_JOINS: u32 = 8;

const FRAMES: usize = MAX_JOINS as usize;

/// The masks of two words, if each of their lanes is the flag of a mask, or an `Or` of such flags.
fn masks_of(w: &mut Walk, width: Width, low: Operand, high: Operand) -> Option<Masks>
    requires { WalkOk w.old × Live (out_of w.old) low × Live (out_of w.old) high }
    ensures { MasksFor w.old w.new width low high result }
{
    let words = Words {
        width,
        low,
        high,
        depth: MAX_JOINS,
    };
    shallow::run(w, words, FixedStack::<_, FRAMES>::new())
}

/// The line that shifts the word down, if `a` is an `Or` of the word and that line.
fn folded(w: &Walk, a: Operand) -> Option<Line>
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { FoldStep w.now a result }
{
    let line = defined(w, a)?;
    let upper = defined(w, line.rhs)?;
    if lanes::same(line.op, OR)
        && lanes::same(upper.op, SHR)
        && upper.w == Width::W64
        && same(upper.lhs, line.lhs)
    {
        Some(upper)
    } else {
        None
    }
}

/// The word whose lanes of `width` were all folded into the low lane of `a`.
fn unfolded(w: &Walk, a: Operand, width: Width) -> Option<Operand>
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { FoldedTo w.now a width result }
{
    let (mut from, mut low) = (a, width);
    while low != Width::W64 {
        let step = folded(w, from)?;
        if !same(step.rhs, imm(word::bits(low) as u64)) {
            return None;
        }
        from = step.lhs;
        low = lanes::twice(low);
    }
    Some(from)
}

/// The width of the lanes that the last shift moved.
fn width_of(count: Operand) -> Option<Width> {
    match count {
        Operand::Imm { bits: 8 } => Some(Width::W8),
        Operand::Imm { bits: 16 } => Some(Width::W16),
        Operand::Imm { bits: 32 } => Some(Width::W32),
        _ => None,
    }
}

/// A general register that holds the top bits of the words.
pub fn tops_in(w: &mut Walk, width: Width, lhs: Operand, rhs: Operand) -> Operand
    requires { WalkOk w.old × Live (out_of w.old) lhs × Live (out_of w.old) rhs }
    ensures {
        LineIn w.old w.new Dest.Fresh
          (record { op = LaneOp.Vector VectorOp.Tops; w = width; lhs = lhs; rhs = rhs })
          result
    }
{
    let dst = w.target(Dest::Fresh);
    let line = Inst::Lanes {
        op: TOPS,
        w: width,
        dst,
        lhs,
        rhs,
    };
    w.define(line, dst, known::ANY)
}

/// The masks of a word of flags, or of the two words whose `Or` it is.
fn masks_of_word(w: &mut Walk, width: Width, word: Operand) -> Option<Masks>
    requires { WalkOk w.old × Live (out_of w.old) word }
    ensures { MasksOfWord w.old w.new width word result }
{
    let halves = defined(w, word)?;
    if lanes::same(halves.op, OR) {
        masks_of(w, width, halves.lhs, halves.rhs)
    } else {
        masks_of(w, width, word, word)
    }
}

/// What the top bits of masks hold where no flag is 1.
pub fn none_of(width: Width, holds: bool) -> u64
    ensures { NoneIs width holds result }
{
    if holds {
        0
    } else {
        (1u64 << (16 / word::bytes(width))) - 1
    }
}

/// A register with the top bits of masks, and what it holds where no flag is 1.
#[derive(Clone, Copy)]
struct Tested {
    tops: Operand,
    none: u64,
}

/// Whether the register differs from what it holds where no flag is 1, or the opposite for `Eq`.
fn test_of(t: Tested, cond: Cond) -> Test
    ensures { result ≡ Test.Int cond Width.W32 t.tops (Operand.Imm t.none) }
{
    Test::Int {
        cond,
        w: Width::W32,
        lhs: t.tops,
        rhs: imm(t.none),
    }
}

/// The top bits of the masks whose flag the low `read` bits of `a` hold, if `a` is such a fold,
/// moved from a vector register.
fn across(w: &mut Walk, read: Width, a: Operand) -> Option<Tested>
    requires { WalkOk w.old × Live (out_of w.old) a }
    ensures { Across w.old w.new read a result }
{
    let src = moved_from(w, a)?;
    let width = width_of(folded(w, src)?.rhs)?;
    if word::bits(read) > word::bits(width) || !lanes::has(&w.t.lanes, TOPS, width) {
        return None;
    }
    let word = unfolded(w, src, width)?;
    let masks = masks_of_word(w, width, word)?;
    let tops = tops_in(w, width, masks.low, masks.high);
    let none = none_of(width, masks.holds);
    Some(Tested { tops, none })
}

/// The low `read` bits of such a fold, as the flag of a test of the masks.
pub fn flag(w: &mut Walk, dest: Dest, read: Width, a: Operand) -> Option<Operand>
    requires { WalkOk w.old × Aimed (out_of w.old) dest × Live (out_of w.old) a }
    ensures { FlagIs w.old w.new dest read a result }
{
    let found = across(w, read, a)?;
    let test = test_of(found, Cond::Ne);
    Some(arith::set(w, dest, test))
}

/// A test of such a fold against 0, as a test of the masks.
pub fn asked(w: &mut Walk, test: Test) -> Option<Test>
    requires { WalkOk w.old × LiveTest (out_of w.old) test }
    ensures { Asked w.old w.new test result }
{
    let Test::Int {
        cond: cond @ (Cond::Eq | Cond::Ne),
        w: read,
        lhs,
        rhs: Operand::Imm { bits: 0 },
    } = test
    else {
        return None;
    };
    let found = across(w, read, lhs)?;
    Some(test_of(found, cond))
}
