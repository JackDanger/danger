// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What ends a loop: a counter, its step and its bound.

ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.Bounds.Unrolling use Blocks };

use crate::analyses::Analyses;
use crate::blocks::input_from;
use crate::ssa::roles::{Role, Roles};
use crate::unroll::counted::{MAX_COPIES, Tables, are_blocks};
use crate::unroll::measure::{def, is_written_in, leaves};
use crate::values::eval;
use ids::{Label, Run};
use machine::Width;
use mid::{BLOCKS, BinOp, Cond, Func, Inst, Operand, REGS, Reg, Term, Test};
use mid_flow::loops::Within;
use mid_func::operand::{imm, reg, same};
use support::word;

/// `base + by`, modulo 2^64. On one way round a loop, `by` may be a guess (`number_on_way`).
#[derive(Clone, Copy)]
pub struct Sum {
    pub base: Reg,
    pub by: u64,
}

/// The largest step or offset that is read as part of a count.
const MAX_STEP: u64 = 4096;

pub fn is_negative(x: u64) -> bool {
    word::signed(x) < 0
}

pub fn sum_of(f: &Func, t: &Tables, r: Reg) -> Sum
    requires { Good f.now }
{
    if let Inst::Bin {
        op: BinOp::Add,
        s,
        lhs: Operand::Reg { reg: base },
        rhs: Operand::Imm { bits },
        ..
    } = def(f, t, r)
    {
        let by = word::sign_extend(word::width_of(s), bits);
        if by <= MAX_STEP || word::neg(by) <= MAX_STEP {
            return Sum { base, by };
        }
    }
    if let Inst::Bin {
        op: BinOp::Add,
        lhs: Operand::Reg { reg: x },
        rhs: Operand::Reg { reg: y },
        ..
    } = def(f, t, r)
    {
        if let Some(by) = number_on_way(f, t, y) {
            return Sum { base: x, by };
        }
        if let Some(by) = number_on_way(f, t, x) {
            return Sum { base: y, by };
        }
    }
    Sum { base: r, by: 0 }
}

/// A guess: the small number that the register takes from a phi, where the way brings it one.
fn number_on_way(f: &Func, t: &Tables, r: Reg) -> Option<u64>
    requires { Good f.now }
{
    if !are_blocks(f, t, t.way) {
        return None;
    }
    let Inst::Move {
        src: Operand::Reg { reg: phi },
        ..
    } = def(f, t, r)
    else {
        return None;
    };
    for k in 0..t.way.len {
        let from = t.members[(t.way.first + k) as usize];
        if let Some(Operand::Imm { bits }) = input_from(f, from, phi) {
            return if bits <= MAX_STEP { Some(bits) } else { None };
        }
    }
    None
}

/// A phi of the head that each turn steps by a constant.
#[derive(Drop)]
struct Counter {
    phi: Reg,
    by: u64,
}

fn differs(step: Option<u64>, by: u64) -> bool {
    match step {
        None => false,
        Some(earlier) => earlier != by,
    }
}

/// The step that each block of the loop which writes `phi` adds to `result`.
fn step_of(f: &Func, t: &Tables, blocks: Run, phi: Reg, res: Reg) -> Option<u64>
    requires { Good f.now × Blocks f.now t.now blocks }
{
    let mut step = None;
    for k in 0..blocks.len {
        if let Some(src) = input_from(f, t.members[(blocks.first + k) as usize], phi) {
            let Operand::Reg { reg: next } = src else {
                return None;
            };
            let sum = sum_of(f, t, next);
            if sum.base.id != res.id || sum.by == 0 || differs(step, sum.by) {
                return None;
            }
            step = Some(sum.by);
        }
    }
    step
}

fn counter_of(f: &Func, roles: &Roles, t: &Tables, blocks: Run, res: Reg) -> Option<Counter>
    requires { Good f.now × Blocks f.now t.now blocks }
{
    let Inst::Move {
        src: Operand::Reg { reg: phi },
        ..
    } = def(f, t, res)
    else {
        return None;
    };
    if phi.id as usize >= REGS {
        return None;
    }
    let Role::Phi { block, .. } = roles.of[phi.id as usize] else {
        return None;
    };
    if block.id != t.members[blocks.first as usize].id {
        return None;
    }
    let by = step_of(f, t, blocks, phi, res)?;
    Some(Counter { phi, by })
}

/// The loop goes on while `phi + ahead` is in this relation to `bound`, and a turn adds `step`.
#[derive(Clone, Copy)]
pub struct Count {
    pub phi: Reg,
    pub step: u64,
    pub ahead: u64,
    pub cond: Cond,
    pub w: Width,
    pub bound: Operand,
}

fn is_invariant(f: &Func, t: &Tables, blocks: Run, bound: Operand) -> bool
    requires { Good f.now × Blocks f.now t.now blocks }
{
    match bound {
        Operand::Imm { .. } => true,
        Operand::Reg { reg } => !is_written_in(f, t, blocks, reg),
    }
}

/// Reads the test under which the loop goes on as one of a counter, on its left, against a bound.
fn counted_by(f: &Func, roles: &Roles, t: &Tables, blocks: Run, test: Test) -> Option<Count>
    requires { Good f.now × Blocks f.now t.now blocks }
{
    let Test::Int {
        cond,
        lhs: Operand::Reg { reg: moving },
        rhs: bound,
        ..
    } = test
    else {
        return None;
    };
    if eval::is_signed(cond) || cond == Cond::Eq || !is_invariant(f, t, blocks, bound) {
        return None;
    }
    if let Inst::Bin {
        op: BinOp::Sub,
        lhs: end,
        rhs: Operand::Reg { reg: from },
        ..
    } = def(f, t, moving)
    {
        return counted_by_rest(f, roles, t, blocks, test, end, from);
    }
    counted_to(f, roles, t, blocks, test, 0)
}

/// Reads `end - from` against a small constant as a test of `from` against `end`.
fn counted_by_rest(
    f: &Func,
    roles: &Roles,
    t: &Tables,
    blocks: Run,
    test: Test,
    end: Operand,
    from: Reg,
) -> Option<Count>
    requires { Good f.now × Blocks f.now t.now blocks }
{
    let Test::Int {
        cond,
        w,
        rhs: Operand::Imm { bits },
        ..
    } = test
    else {
        return None;
    };
    let turned = match cond {
        Cond::Uge => Cond::Ule,
        Cond::Ugt => Cond::Ult,
        Cond::Ne if bits == 0 => Cond::Ult,
        _ => return None,
    };
    if bits > MAX_STEP || !is_invariant(f, t, blocks, end) {
        return None;
    }
    let direct = Test::Int {
        cond: turned,
        w,
        lhs: reg(from),
        rhs: end,
    };
    counted_to(f, roles, t, blocks, direct, bits)
}

/// Reads the test as one of a counter, given that it holds of its left side plus `more`.
fn counted_to(
    f: &Func,
    roles: &Roles,
    t: &Tables,
    blocks: Run,
    test: Test,
    more: u64,
) -> Option<Count>
    requires { Good f.now × Blocks f.now t.now blocks }
{
    let Test::Int {
        cond,
        w,
        lhs: Operand::Reg { reg: moving },
        rhs: bound,
    } = test
    else {
        return None;
    };
    let sum = sum_of(f, t, moving);
    match counter_of(f, roles, t, blocks, sum.base) {
        None => None,
        Some(Counter { phi, by }) => Some(Count {
            phi,
            step: by,
            ahead: word::add(sum.by, more),
            cond,
            w,
            bound,
        }),
    }
}

pub fn counted_at(
    f: &Func,
    a: &Analyses,
    roles: &Roles,
    t: &Tables,
    blocks: Run,
    b: Label,
) -> Option<Count>
    requires { Good f.now × Blocks f.now t.now blocks × (b.id < f.now.nblocks) }
{
    let row = f.blocks[b.id as usize];
    let term = row.term;
    let Term::Branch {
        test: Test::Int { cond, w, lhs, rhs },
        yes,
        no,
    } = term
    else {
        return None;
    };
    let head = t.members[blocks.first as usize];
    let cond = if leaves(f, a, head, no) {
        cond
    } else if leaves(f, a, head, yes) {
        eval::negated(cond)
    } else {
        return None;
    };
    let direct = counted_by(f, roles, t, blocks, Test::Int { cond, w, lhs, rhs });
    if let Some(_) = direct {
        return direct;
    }
    let turned = Test::Int {
        cond: eval::swapped(cond),
        w,
        lhs: rhs,
        rhs: lhs,
    };
    counted_by(f, roles, t, blocks, turned)
}

/// The count read from the last block whose test ends the loop by a counter.
pub fn count_of(f: &Func, a: &Analyses, roles: &Roles, t: &Tables, blocks: Run) -> Option<Count>
    requires { Good f.now × Blocks f.now t.now blocks }
{
    let mut k = blocks.len;
    while k > 0 {
        k -= 1;
        let found = counted_at(
            f,
            a,
            roles,
            t,
            blocks,
            t.members[(blocks.first + k) as usize],
        );
        if let Some(_) = found {
            return found;
        }
    }
    None
}

/// Whether the count starts at a value that the loop round `entry` joins or carries, as where a
/// `filter` takes up its search again.
fn resumes(f: &Func, a: &Analyses, roles: &Roles, t: &Tables, entry: Label, from: Reg) -> bool
    requires { Good f.now × (entry.id < f.now.nblocks) }
{
    let Inst::Move {
        src: Operand::Reg { reg: phi },
        ..
    } = def(f, t, sum_of(f, t, from).base)
    else {
        return false;
    };
    let Role::Phi { block, .. } = roles.of[phi.id as usize % REGS] else {
        return false;
    };
    match a.loops.innermost(entry) {
        Within::Loop { head } => (block.id as usize) < BLOCKS && a.loops.is_in(head, block),
        Within::None => false,
    }
}

/// Whether the loop counts up from 0 or down to it, as a search of a whole list does.
pub fn covers_list(
    f: &Func,
    a: &Analyses,
    roles: &Roles,
    t: &Tables,
    entry: Label,
    count: Count,
) -> bool
    requires { Good f.now × (entry.id < f.now.nblocks) }
{
    let start = input_from(f, entry, count.phi);
    if count.goes_down() {
        return match start {
            Some(Operand::Reg { reg }) if resumes(f, a, roles, t, entry, reg) => false,
            _ => same(count.bound, imm(0)),
        };
    }
    match start {
        Some(src) => same(src, imm(0)) && count.goes_up(),
        None => false,
    }
}

/// `base * times + by`, modulo 2^64.
#[derive(Clone, Copy)]
struct Multiple {
    base: Reg,
    times: u64,
    by: u64,
}

fn multiple_of(f: &Func, t: &Tables, r: Reg) -> Multiple
    requires { Good f.now }
{
    let outer = sum_of(f, t, r);
    let (of, times) = match def(f, t, outer.base) {
        Inst::Bin {
            op,
            lhs: Operand::Reg { reg },
            rhs: Operand::Imm { bits },
            ..
        } if op == BinOp::Mul || (op == BinOp::Shl && bits < 8) => {
            (
                reg,
                if op == BinOp::Mul {
                    bits
                } else {
                    1 << bits % 8
                },
            )
        }
        _ => (outer.base, 1),
    };
    let inner = sum_of(f, t, of);
    Multiple {
        base: inner.base,
        times,
        by: word::add(word::mul(inner.by, times), outer.by),
    }
}

/// How far the bound lies above the start, if that is a small number.
fn apart(f: &Func, t: &Tables, start: Reg, bound: Reg) -> Option<u64>
    requires { Good f.now }
{
    let (low, high) = (multiple_of(f, t, start), multiple_of(f, t, bound));
    let by = word::sub(high.by, low.by);
    let is_alike = low.base.id == high.base.id && low.times == high.times;
    (is_alike && by <= MAX_APART).then_some(by)
}

/// The most that a loop between two such values may cover.
const MAX_APART: u64 = 8;

/// How many turns the loop takes, or one more than the limit if that is more or is not known.
pub fn trip_count(f: &Func, t: &Tables, entry: Label, count: Count) -> u32
    requires { Good f.now × (entry.id < f.now.nblocks) }
{
    let (start, bound) = match (input_from(f, entry, count.phi), count.bound) {
        (Some(Operand::Imm { bits: start }), Operand::Imm { bits: bound }) => (start, bound),
        (Some(Operand::Reg { reg: start }), Operand::Reg { reg: bound }) if count.goes_up() => {
            match apart(f, t, start, bound) {
                Some(by) => (0, by),
                None => return MAX_COPIES + 1,
            }
        }
        _ => return MAX_COPIES + 1,
    };
    let mut at = word::add(start, count.ahead);
    let mut n = 1;
    while n <= MAX_COPIES && eval::compare(count.cond, count.w, at, bound) {
        at = word::add(at, count.step);
        n += 1;
    }
    n
}

impl Count {
    pub fn goes_up(self) -> bool {
        !is_negative(self.step)
            && !is_negative(self.ahead)
            && (self.cond == Cond::Ult || self.cond == Cond::Ule || self.cond == Cond::Ne)
    }

    pub fn goes_down(self) -> bool {
        is_negative(self.step)
            && (self.ahead == 0 || is_negative(self.ahead))
            && (self.cond == Cond::Ugt || self.cond == Cond::Uge || self.cond == Cond::Ne)
    }
}
