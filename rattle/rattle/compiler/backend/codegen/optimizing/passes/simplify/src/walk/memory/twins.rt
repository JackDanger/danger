// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Two words that the same lines make of neighbors in memory are computed as the halves of one
//! vector register, where an `Or` or an `And` joins them under a mask. `core`'s searches of bytes
//! are written so.

ghost { from Rattle.mid.types use BinOp, Operand };
ghost { from Rattle.simplify.specs.Rules.Matching use Bitwise };
ghost {
  from Rattle.simplify.specs.Rules.Twins use
    Copied, Halved, JointIs, LinkIs, PartsIs, PlaceIs, Twinned, Whole, halving, pair_levels,
    twin_levels, twinning
};
ghost { from Rattle.simplify.specs.TheConstants use walk-memory-twins-MAX_DEPTH as MAX_DEPTH };
ghost {
  from Rattle.simplify.specs.Walk.Told use
    Aimed, Holding, Live, Valued, WalkOk, out_of, values_of, word_of
};
ghost { from Rattle.stack.specs.Machine use lifted };
ghost { from Rattle.walk_rules.specs.Lemmas.Arith use P };
ghost { from Rattle.walk_rules.specs.Lemmas.Arms.Kit use On };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::values::known;
use crate::walk::arith;
use crate::walk::deciding::cheaper::is_local;
use crate::walk::lanes::moved;
use crate::walk::lanes::sides::{Sides, step_both};
use crate::walk::memory::{is_current, key_of, load_at};
use crate::walk::state::{Dest, Stage, Walk};
use crate::walk::tables::values::{def, resolved};
use ids::Class;
use machine::{Size, Width};
use mid::{Addr, BinOp, Inst, LaneOp, Operand};
use mid_func::lanes;
use mid_func::operand::{reg, same, same_start};
use shallow::{Descent, FixedStack, Nested, run};
use stack::Step;

/// How many lines stand one behind another in a word.
const MAX_DEPTH: u32 = 9;

const ROOM: usize = MAX_DEPTH as usize + 1;

/// How many pairs of words follow the first.
const MAX_PAIRS: usize = 4;

/// With fewer lines, the moves back to general registers cost more than the lanes save.
const MIN_LINES: u32 = 15;

#[derive(Clone, Copy)]
pub struct Parts {
    op: BinOp,
    lhs: Operand,
    rhs: Operand,
}

fn is_whole(op: BinOp) -> bool
    ensures { T result → Whole op }
{
    match op {
        BinOp::And | BinOp::Or | BinOp::Xor | BinOp::Add => true,
        _ => false,
    }
}

/// The line of this block that makes the word, if the machine's lanes of 64 bits do the same.
fn parts_of(w: &Walk, x: Operand) -> Option<Parts>
    requires { WalkOk w.now × Live (out_of w.now) x }
    ensures { PartsIs (out_of w.now) (values_of w.now) x result }
{
    if !is_local(&w.t.values, w.block, x) {
        return None;
    }
    match def(w.out, &w.t.values, x) {
        Inst::Bin {
            op,
            s: Size::S64,
            lhs,
            rhs,
            ..
        } if is_whole(op) && lanes::has(&w.t.lanes, LaneOp::Each { op }, Width::W64) => Some(Parts {
            op,
            lhs,
            rhs,
        }),
        _ => None,
    }
}

/// Where this block loaded the word, if memory still holds it.
fn place(w: &Walk, x: Operand) -> Option<Addr>
    requires { WalkOk w.now × Live (out_of w.now) x }
    ensures { PlaceIs w.now x result }
{
    let Inst::Load { addr, .. } = def(w.out, &w.t.values, x) else {
        return None;
    };
    let (table, dom) = (&w.t.table, &w.analyses.dom);
    if is_local(&w.t.values, w.block, x)
        && is_current(table, dom, w.block, w.version.nth, x, Width::W64, addr)
    {
        return Some(addr);
    }
    None
}

/// How many lines make the two words, if they are made alike.
fn alike(w: &Walk, x: Operand, y: Operand) -> Option<u32>
    requires { WalkOk w.now × Live (out_of w.now) x × Live (out_of w.now) y }
{
    let mut parts = Descent::<_, ROOM>::new((x, y), MAX_DEPTH);
    let mut count: u32 = 0;
    while let Some(((x, y), depth)) = parts.next() {
        let a = resolved(w.out, &w.t.values, x);
        if same(a, resolved(w.out, &w.t.values, y)) {
            if is_local(&w.t.values, w.block, a) {
                return None;
            }
            continue;
        }
        count = count.saturating_add(2);
        if let (Some(low), Some(high)) = (place(w, x), place(w, y)) {
            if !same_start(low, high) || low.disp as i64 + 8 != high.disp as i64 {
                return None;
            }
            continue;
        }
        let p = parts_of(w, x)?;
        let q = parts_of(w, y)?;
        if depth == 0 || p.op != q.op {
            return None;
        }
        parts.enter_both((p.lhs, q.lhs), (p.rhs, q.rhs));
    }
    Some(count)
}

fn is_made_by(w: &Walk, op: BinOp, x: Operand) -> bool
    requires { WalkOk w.now × Live (out_of w.now) x }
{
    match parts_of(w, x) {
        Some(p) => p.op == op,
        None => false,
    }
}

/// The line by which `op` makes `x`, with the rest of a chain on the left.
fn link(w: &Walk, op: BinOp, x: Operand) -> Option<Parts>
    requires { WalkOk w.now × Live (out_of w.now) x × Bitwise op }
    ensures { LinkIs (out_of w.now) (values_of w.now) op x result }
{
    let p = parts_of(w, x)?;
    if p.op != op {
        return None;
    }
    if is_made_by(w, op, p.rhs) && !is_made_by(w, op, p.lhs) {
        return Some(Parts {
            op,
            lhs: p.rhs,
            rhs: p.lhs,
        });
    }
    Some(p)
}

/// How many lines make `x`, if `op` joins it from pairs of words that are made alike.
fn lines(w: &Walk, op: BinOp, x: Operand) -> Option<u32>
    requires { WalkOk w.now × Live (out_of w.now) x × Bitwise op }
{
    let mut rest = x;
    let mut count: u32 = 0;
    for pairs in 0..MAX_PAIRS + 1 {
        let t = link(w, op, rest)?;
        if let Some(first) = alike(w, t.lhs, t.rhs) {
            return Some(count.saturating_add(first).saturating_add(1));
        }
        if pairs == MAX_PAIRS {
            break;
        }
        let u = link(w, op, t.lhs)?;
        let last = alike(w, u.rhs, t.rhs)?;
        count = count.saturating_add(last).saturating_add(2);
        rest = u.lhs;
    }
    None
}

/// The word in a vector register.
fn on_lanes(w: &mut Walk, x: Operand) -> Operand
    requires { WalkOk w.old × Live (out_of w.old) x }
    ensures { Copied w.old w.new x result }
{
    let Some(addr) = place(w, x) else {
        return reg(moved(w, Dest::Fresh, x));
    };
    let key = key_of(w.version.nth, Class::Float, Width::W64, addr);
    load_at(w, Dest::Fresh, Class::Float, Width::W64, addr);
    match w.t.table.find(&w.analyses.dom, &key, w.block) {
        Some(word) => word,
        None => reg(moved(w, Dest::Fresh, x)),
    }
}

/// Two words to put side by side, and how many lines may be followed behind them.
#[derive(Clone, Copy)]
pub struct Twins {
    x: Operand,
    y: Operand,
    depth: u32,
}

/// A line of both words that waits for its left operands, or has them and waits for the right.
#[derive(Clone, Copy)]
pub enum Operands {
    Left { op: BinOp, right: Twins },
    Right { op: BinOp, left: Sides },
}

impl Nested<Twins> for Walk<'_> {
    type Frame = Operands;

    type Value = Sides;

    ghost contract = { lifted twinning };

    ghost levels = { twin_levels };

    fn start(&mut self, twins: Twins) -> Step<Twins, Operands, Sides> {
        if let (Some(p), Some(q)) = (parts_of(self, twins.x), parts_of(self, twins.y)) {
            if twins.depth > 0 && p.op == q.op {
                let depth = twins.depth - 1;
                let left = Twins {
                    x: p.lhs,
                    y: q.lhs,
                    depth,
                };
                let right = Twins {
                    x: p.rhs,
                    y: q.rhs,
                    depth,
                };
                return Step::Call(left, Operands::Left { op: p.op, right });
            }
        }
        let own = on_lanes(self, twins.x);
        let mate = on_lanes(self, twins.y);
        Step::Done(Sides { own, mate })
    }

    fn resume(&mut self, line: Operands, sides: Sides) -> Step<Twins, Operands, Sides> {
        match line {
            Operands::Left { op, right } => Step::Call(right, Operands::Right { op, left: sides }),
            Operands::Right { op, left } => {
                Step::Done(step_both(self, LaneOp::Each { op }, Width::W64, left, sides))
            }
        }
    }
}

/// Both words, side by side in vector registers.
fn both(w: &mut Walk, x: Operand, y: Operand, depth: u32) -> Sides
    requires { WalkOk w.old × Live (out_of w.old) x × Live (out_of w.old) y × (depth ≤ MAX_DEPTH) }
    ensures { Twinned w.old w.new x y result }
{
    run(w, Twins { x, y, depth }, FixedStack::<_, ROOM>::new())
}

/// A word that `op` joins from pairs, and how many may follow the first.
#[derive(Clone, Copy)]
pub struct Pairs {
    op: BinOp,
    x: Operand,
    more: usize,
}

impl Nested<Pairs> for Walk<'_> {
    /// The last pair, which waits for those before it.
    type Frame = Parts;

    type Value = Sides;

    ghost contract = { lifted halving };

    ghost levels = { pair_levels };

    fn start(&mut self, pairs: Pairs) -> Step<Pairs, Parts, Sides> {
        let Pairs { op, x, more } = pairs;
        let Some(t) = link(self, op, x) else {
            return Step::Done(both(self, x, x, 0));
        };
        if let (None, Some(u)) = (alike(self, t.lhs, t.rhs), link(self, op, t.lhs)) {
            if more > 0 {
                let rest = Pairs {
                    op,
                    x: u.lhs,
                    more: more - 1,
                };
                return Step::Call(rest, Parts { lhs: u.rhs, ..t });
            }
        }
        Step::Done(both(self, t.lhs, t.rhs, MAX_DEPTH))
    }

    fn resume(&mut self, pair: Parts, rest: Sides) -> Step<Pairs, Parts, Sides> {
        let last = both(self, pair.lhs, pair.rhs, MAX_DEPTH);
        Step::Done(step_both(self, LaneOp::Each { op: pair.op }, Width::W64, rest, last))
    }
}

/// Two words in vector registers, which `op` joins to `x`.
fn halves(w: &mut Walk, op: BinOp, x: Operand) -> Sides
    requires { WalkOk w.old × Live (out_of w.old) x × Bitwise op }
    ensures { Halved w.old w.new op x result }
{
    let more = MAX_PAIRS;
    run(w, Pairs { op, x, more }, FixedStack::<_, MAX_PAIRS>::new())
}

/// The word in a general register.
fn as_word(w: &mut Walk, src: Operand) -> Operand
    requires { WalkOk w.old × Live (out_of w.old) src }
    ensures { Copied w.old w.new src result }
{
    let dst = w.target(Dest::Fresh);
    w.define(Inst::Move { dst, src }, dst, known::ANY)
}

/// The operation that joins `a` from enough lines. It waits for the last walk, so that the loads
/// have their addresses. A line that something else reads too is then computed twice.
fn joint(w: &Walk, s: Size, a: Operand) -> Option<BinOp>
    requires { WalkOk w.now × Live (out_of w.now) a }
    ensures { JointIs result }
{
    if w.stage != Stage::Last || s != Size::S64 {
        return None;
    }
    let op = parts_of(w, a)?.op;
    if op != BinOp::Or && op != BinOp::And {
        return None;
    }
    if lines(w, op, a)? < MIN_LINES {
        return None;
    }
    Some(op)
}

/// `a & mask`.
pub fn masked(w: &mut Walk, dest: Dest, s: Size, a: Operand, mask: u64) -> Operand
    requires { WalkOk w.old × Aimed (out_of w.old) dest × Live (out_of w.old) a × (mask < P s) }
    ensures {
        Valued w.old w.new dest (Holding a) (word_of (On s BinOp.And a (Operand.Imm mask))) result
    }
{
    let Some(op) = joint(w, s, a) else {
        return arith::masked(w, dest, s, a, mask);
    };
    let two = halves(w, op, a);
    let low = as_word(w, two.own);
    let high = as_word(w, two.mate);
    let word = arith::plain(w, Dest::Fresh, op, Size::S64, low, high);
    arith::masked(w, dest, s, word, mask)
}
