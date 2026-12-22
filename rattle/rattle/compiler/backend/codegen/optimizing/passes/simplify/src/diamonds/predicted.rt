// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Branches that are better left to the processor's prediction than flattened, since a `Select`
//! makes what follows wait for the test.

ghost { from Rattle.mid.specs.Shape use Within as Within_ };
ghost { from Rattle.simplify.specs.Kept use Good };

use crate::edit::{Written, written_by};
use ids::{Label, Run};
use mid::{Addr, BLOCKS, Base, BinOp, Func, INSTS, Index, Inst, Operand, Reg, Term, Test};
use mid_func::operand::{is_imm, reg, same};
use shallow::{Descent, FixedStack};

/// Whether the test reads the result of a division in the run, which is slow. One by a number does
/// not count, since the walk makes it products or a shift.
pub fn tests_quotient(f: &Func, insts: Run, test: Test) -> bool
    requires { Good f.now × Within_ insts f.now.ninsts }
{
    let Test::Int { lhs, rhs, .. } = test else {
        return false;
    };
    for k in insts.first..insts.first + insts.len {
        if let Inst::Div { dst, rhs: by, .. } = f.insts[k as usize] {
            if !is_imm(by) && (same(lhs, reg(dst)) || same(rhs, reg(dst))) {
                return true;
            }
        }
    }
    false
}

/// Whether the run writes the operand by a subtraction, which it may then cut to a width.
pub fn is_difference(f: &Func, insts: Run, operand: Operand) -> bool
    requires { Good f.now × Within_ insts f.now.ninsts }
{
    let mut at = operand;
    let mut k = insts.len;
    while k > 0 {
        k -= 1;
        let inst = f.insts[(insts.first + k) as usize];
        match inst {
            Inst::Bin {
                op: BinOp::Sub,
                dst,
                ..
            } if same(at, reg(dst)) => return true,
            Inst::Zext { dst, src, .. } | Inst::AssumeFits { dst, src, .. } if same(at, reg(dst)) =>
                { at = reg(src) }
            _ => {}
        }
    }
    false
}

/// How many jumps may lie before the switch.
const MAX_JUMPS: usize = 3;

/// The register of the address most likely to change: its index, or else its base.
fn varying_part(addr: Addr, otherwise: Reg) -> Reg {
    match addr.index {
        Index::Scaled { reg, .. } => reg,
        Index::None => match addr.base {
            Base::Reg { reg } => reg,
            Base::Area => otherwise,
        },
    }
}

/// What `at` is mainly computed from, where the instruction writes it.
fn source(inst: &Inst, at: Reg) -> Reg {
    match *inst {
        Inst::Move {
            dst,
            src: Operand::Reg { reg },
        }
        | Inst::Bin {
            dst,
            lhs: Operand::Reg { reg },
            ..
        }
        | Inst::Zext { dst, src: reg, .. }
        | Inst::AssumeFits { dst, src: reg, .. }
            if dst.id == at.id => reg,
        Inst::Load { dst, addr, .. } | Inst::Lea { dst, addr } if dst.id == at.id => {
            varying_part(addr, at)
        }
        _ => at,
    }
}

/// What `after` is computed from at the start of the run.
pub fn source_before(f: &Func, insts: Run, after: Reg) -> Reg
    requires { Good f.now × Within_ insts f.now.ninsts }
{
    let mut at = after;
    let mut k = insts.len;
    while k > 0 {
        k -= 1;
        at = source(&f.insts[(insts.first + k) as usize], at);
    }
    at
}

/// The register whose value at the start of `b` picks the case of a switch within `MAX_JUMPS`.
fn picker(f: &Func, b: Label) -> Option<Reg>
    requires { Good f.now × (b.id < f.now.nblocks) }
{
    let mut passed = FixedStack::<Run, MAX_JUMPS>::new();
    let mut at = b;
    for counter in 0..MAX_JUMPS {
        let Term::Jump { to } = f.blocks[at.id as usize].term else {
            break;
        };
        passed.push(f.blocks[at.id as usize].insts);
        at = to;
    }
    let last = &f.blocks[at.id as usize];
    let Term::Switch { on, .. } = last.term else {
        return None;
    };
    let mut found = source_before(f, last.insts, on);
    while let Some(insts) = passed.pop() {
        found = source_before(f, insts, found);
    }
    Some(found)
}

/// Whether the run writes what picks the case of a switch that `b` ends in or jumps to.
pub fn picks_case(f: &Func, insts: Run, b: Label) -> bool
    requires { Good f.now × Within_ insts f.now.ninsts × (b.id < f.now.nblocks) }
{
    match picker(f, b) {
        None => false,
        Some(reg) => source_before(f, insts, reg).id != reg.id,
    }
}

fn row_at(f: &Func, insts: Run, k: u32) -> Inst {
    f.insts[(insts.first as usize + k as usize) % INSTS]
}

pub fn divides(f: &Func, insts: Run) -> bool {
    for k in 0..insts.len {
        if let Inst::Div { .. } = row_at(f, insts, k) {
            return true;
        }
    }
    false
}

/// Whether the block shifts a number by a register, as a test of a mask does.
fn reads_mask(f: &Func, b: Label) -> bool {
    let insts = f.blocks[b.id as usize % BLOCKS].insts;
    for k in 0..insts.len {
        if let Inst::Bin {
            op: BinOp::Shr,
            lhs: Operand::Imm { .. },
            rhs: Operand::Reg { .. },
            ..
        } = row_at(f, insts, k)
        {
            return true;
        }
    }
    false
}

/// Whether the block, or one just after it, tests a mask: what masks leave of a switch.
pub fn leads_to_mask(f: &Func, b: Label) -> bool {
    let block = f.blocks[b.id as usize % BLOCKS];
    let term = block.term;
    let follows = match term {
        Term::Jump { to } => reads_mask(f, to),
        Term::Branch { yes, no, .. } => reads_mask(f, yes) || reads_mask(f, no),
        _ => false,
    };
    follows || reads_mask(f, b)
}

/// Whether the instruction writes `at` from two registers.
fn mixes(inst: &Inst, at: Reg) -> bool {
    match *inst {
        Inst::Bin {
            dst,
            rhs: Operand::Reg { .. },
            ..
        } => dst.id == at.id,
        _ => false,
    }
}

/// Whether the run loads the operand from an address that it computes from `place` and numbers.
fn is_loaded_by(f: &Func, insts: Run, operand: Operand, place: Reg) -> bool
    requires { Good f.now × Within_ insts f.now.ninsts }
{
    let Operand::Reg { reg: loaded } = operand else {
        return false;
    };
    let mut at = loaded;
    let mut k = insts.len;
    while k > 0 && at.id != place.id {
        k -= 1;
        let inst = &f.insts[(insts.first + k) as usize];
        if mixes(inst, at) {
            return false;
        }
        at = source(inst, at);
    }
    at.id == place.id && loaded.id != place.id && loads(f, insts, loaded)
}

fn loads(f: &Func, insts: Run, at: Reg) -> bool
    requires { Good f.now × Within_ insts f.now.ninsts }
{
    for k in insts.first..insts.first + insts.len {
        if let Inst::Load { dst, .. } = f.insts[k as usize] {
            if dst.id == at.id {
                return true;
            }
        }
    }
    false
}

fn loads_operand(f: &Func, insts: Run, operand: Operand) -> bool
    requires { Good f.now × Within_ insts f.now.ninsts }
{
    match operand {
        Operand::Reg { reg } => loads(f, insts, reg),
        Operand::Imm { .. } => false,
    }
}

/// Whether the run computes the operand from what it loads, and from constants.
fn follows_load(f: &Func, insts: Run, operand: Operand) -> bool
    requires { Good f.now × Within_ insts f.now.ninsts }
{
    let mut at = operand;
    let mut k = insts.len;
    while k > 0 {
        k -= 1;
        let inst = f.insts[(insts.first + k) as usize];
        match inst {
            Inst::Load { dst, .. } if same(at, reg(dst)) => return true,
            Inst::Bin { dst, lhs, rhs, .. } if same(at, reg(dst)) && is_imm(rhs) => at = lhs,
            Inst::Select { dst, yes, .. } if same(at, reg(dst)) => at = yes,
            Inst::Un { dst, src, .. }
            | Inst::Zext { dst, src, .. }
            | Inst::Sext { dst, src, .. }
            | Inst::AssumeFits { dst, src, .. }
                if same(at, reg(dst)) => { at = reg(src) }
            _ => {}
        }
    }
    false
}

/// Whether the test compares a number that the run loads, or one that follows from it with a
/// constant.
pub fn tests_load(f: &Func, insts: Run, test: Test) -> bool
    requires { Good f.now × Within_ insts f.now.ninsts }
{
    match test {
        Test::Int { lhs, rhs, .. } => {
            loads_operand(f, insts, lhs)
                || loads_operand(f, insts, rhs)
                || (is_imm(rhs) && follows_load(f, insts, lhs))
        }
        Test::Float { .. } => false,
    }
}

fn computes(f: &Func, insts: Run, at: Reg) -> bool
    requires { Good f.now × Within_ insts f.now.ninsts }
{
    for k in insts.first..insts.first + insts.len {
        if let Inst::Bin { dst, .. } = f.insts[k as usize] {
            if dst.id == at.id {
                return true;
            }
        }
    }
    false
}

/// Whether the test compares a number that the run loads from `place`.
pub fn tests_at(f: &Func, insts: Run, test: Test, place: Operand) -> bool
    requires { Good f.now × Within_ insts f.now.ninsts }
{
    let (Test::Int { lhs, rhs, .. }, Operand::Reg { reg: at }) = (test, place) else {
        return false;
    };
    is_loaded_by(f, insts, lhs, at) || is_loaded_by(f, insts, rhs, at)
}

/// The most lines from a key down to a load, the key's own among them.
const MAX_KEY_DEPTH: u32 = 5;

const KEY_ROOM: usize = MAX_KEY_DEPTH as usize + 1;

fn line_of(f: &Func, insts: Run, at: Reg) -> Option<Inst>
    requires { Good f.now × Within_ insts f.now.ninsts }
{
    for k in insts.first..insts.first + insts.len {
        let inst = f.insts[k as usize];
        if let Written::One { dst } = written_by(&inst) {
            if dst.id == at.id {
                return Some(inst);
            }
        }
    }
    None
}

/// Whether the operand is what the run loads by `place`, or a key that it computes from that, from
/// other loads and from numbers.
fn is_key_at(f: &Func, insts: Run, operand: Operand, place: Reg) -> bool
    requires { Good f.now × Within_ insts f.now.ninsts }
{
    let mut parts = Descent::<Operand, KEY_ROOM>::new(operand, MAX_KEY_DEPTH);
    let mut has_item = false;
    while let Some((part, depth)) = parts.next() {
        let Operand::Reg { reg: at } = part else {
            continue;
        };
        match line_of(f, insts, at) {
            Some(Inst::Load { .. }) => has_item |= is_loaded_by(f, insts, part, place),
            Some(Inst::Bin { lhs, rhs, .. }) if depth > 0 => parts.enter_both(lhs, rhs),
            Some(Inst::Move { src, .. }) if depth > 0 => parts.enter(src),
            Some(Inst::Zext { src, .. } | Inst::Sext { src, .. } | Inst::AssumeFits { src, .. })
                if depth > 0 => parts.enter(reg(src)),
            _ => return false,
        }
    }
    has_item
}

/// Whether the test compares what lies at `place`, or a key of it, with anything but a number. The
/// run does not compute `place`.
pub fn tests_item_at(f: &Func, insts: Run, test: Test, place: Reg) -> bool
    requires { Good f.now × Within_ insts f.now.ninsts }
{
    let (lhs, rhs) = match test {
        Test::Int { lhs, rhs, .. } => (lhs, rhs),
        Test::Float { lhs, rhs, .. } => (reg(lhs), reg(rhs)),
    };
    !is_imm(rhs)
        && !computes(f, insts, place)
        && (is_key_at(f, insts, lhs, place) || is_key_at(f, insts, rhs, place))
}
