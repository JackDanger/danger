// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Drops the cut that clears the upper half of a word, where nothing reads that half: a float of 32
//! bits that a call brought is then used as it came.

pub mod reading;
mod rows;
mod search;
pub mod sent;

ghost { from Rattle.mid.specs.Graph use end_of, line_of, plain };
ghost { from Rattle.mid.specs.Grown use Sized, block_row };
ghost { from Rattle.mid.specs.Shape use Below, line_reads, line_writes, operand_regs };
ghost { from Rattle.mid.specs.TheConstants use REGS };
ghost { from Rattle.mid_flow.specs.Same use SameEdges };
ghost { from Rattle.mid_func.specs.Filled use Room, ids_of };
ghost { from Rattle.mid_func.specs.Fits use InstFits };
ghost { from Rattle.simplify.specs.Kept use Good, Kept as Kept_ };
ghost {
  from Rattle.simplify.specs.Loosening use
    AllEnd, AreFirm, IsTurn, LooseIf, Planned, Reads, Row, Turns, loose_at, moves, on_lowest,
    on_singles
};
ghost { from Rattle.simplify_theory.specs.Loosened use Ends, Fate };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::edit;
use crate::edit::Written;
use machine::{Float, Width};
use mid::{BinOp, FloatOp, Func, Inst, LaneOp, Operand, REGS, Reg, Term, VectorOp};
use mid_func::operand::{imm, reg};
use mid_func::regs::Regs;
use reading::{Reading, of_line, of_test};

#[derive(Drop)]
pub struct Tables {
    /// Something may read the register's upper half.
    pub whole: [bool; REGS],
    /// The register's upper half may come to hold anything.
    pub loose: [bool; REGS],
}

/// A line that gives the low half of what another gives to `dst`.
#[derive(Clone, Copy)]
pub struct Turn {
    pub line: Inst,
    pub dst: Reg,
    /// The other may stay while this operand isn't loose.
    pub first: Operand,
    /// The other only clears the upper half.
    pub cuts: bool,
}

fn on_lanes(op: LaneOp, dst: Reg, lhs: Operand, rhs: Operand) -> Inst
    ensures { result ≡ on_singles op dst lhs rhs }
{
    Inst::Lanes {
        op,
        w: Width::W32,
        dst,
        lhs,
        rhs,
    }
}

fn moved(dst: Reg, src: Operand) -> Option<Turn>
    ensures { result ≡ Some (moves dst src) }
{
    Some(Turn {
        line: Inst::Move { dst, src },
        dst,
        first: reg(dst),
        cuts: true,
    })
}

fn lowest(op: FloatOp, dst: Reg, lhs: Operand, rhs: Operand, first: Reg) -> Option<Turn>
    ensures { result ≡ Some (on_lowest op dst lhs rhs first) }
{
    Some(Turn {
        line: on_lanes(LaneOp::Lowest { op }, dst, lhs, rhs),
        dst,
        first: reg(first),
        cuts: false,
    })
}

/// A line on both lanes turns too: some machines are slow on what the other lane may hold.
fn turn_of(inst: Inst) -> Option<Turn>
    ensures { IfSome result (IsTurn inst) }
{
    match inst {
        Inst::Zext {
            from: Width::W32,
            dst,
            src,
        } => moved(dst, reg(src)),
        Inst::Lanes {
            op: LaneOp::Vector {
                op: VectorOp::ZipLow,
            },
            w: Width::W32,
            dst,
            lhs,
            rhs: Operand::Imm { bits: 0 },
        } => moved(dst, lhs),
        Inst::Lanes {
            op: LaneOp::Float { op },
            w: Width::W32,
            dst,
            lhs,
            rhs,
        } => lowest(op, dst, lhs, rhs, dst),
        Inst::FloatBin {
            op,
            f: Float::F32,
            dst,
            lhs,
            rhs,
        } => lowest(op, dst, reg(lhs), reg(rhs), lhs),
        Inst::FloatNeg {
            f: Float::F32,
            dst,
            src,
        } => Some(Turn {
            line: on_lanes(
                LaneOp::Each { op: BinOp::Xor },
                dst,
                reg(src),
                imm(0x8000_0000),
            ),
            dst,
            first: reg(src),
            cuts: false,
        }),
        _ => None,
    }
}

fn is_loose(loose: &[bool; REGS], a: Operand) -> bool
    requires { Below REGS (operand_regs a) }
    ensures { LooseIf loose.now a result }
{
    match a {
        Operand::Reg { reg } => loose[reg.id as usize],
        Operand::Imm { .. } => false,
    }
}

/// Selection has the lowest floats of vector registers alone.
fn is_taken(f: &Func, line: Inst) -> bool {
    match line {
        Inst::Lanes {
            op: LaneOp::Lowest { .. },
            lhs,
            rhs,
            ..
        } => search::is_float(f, lhs) && search::is_float(f, rhs),
        _ => true,
    }
}

fn turned(f: &Func, loose: &[bool; REGS], inst: Inst) -> Option<Inst>
    requires { Below REGS (line_reads (plain inst)) × Below REGS (line_writes (plain inst)) }
    ensures { IfSome result (Turns (loose_at loose.now) inst) }
{
    let turn = turn_of(inst)?;
    if !is_taken(f, turn.line) {
        return None;
    }
    if is_loose(loose, reg(turn.dst)) && is_loose(loose, turn.first) {
        Some(turn.line)
    } else {
        None
    }
}

fn are_firm(loose: &[bool; REGS], list: &Regs) -> bool
    requires { Room list.now × Below REGS (ids_of list.now) }
    ensures { T result → AreFirm loose.now (ids_of list.now) }
{
    for k in 0..list.len {
        if loose[list.regs[k].id as usize] {
            return false;
        }
    }
    true
}

/// Whether the line does the same with anything in the upper halves of loose registers.
fn suits(f: &Func, loose: &[bool; REGS], inst: Inst, it: Reading) -> bool
    requires { Sized f.now × InstFits f.now inst × Reads inst it }
    ensures { T result → Fate (loose_at loose.now) (line_of f.now inst) (line_of f.now inst) }
{
    if is_loose(loose, it.whole.a) || is_loose(loose, it.whole.b) {
        return false;
    }
    if !is_loose(loose, it.passed.a) && !is_loose(loose, it.passed.b) {
        return true;
    }
    match edit::written_by(&inst) {
        Written::One { dst } => it.stays && is_loose(loose, reg(dst)),
        _ => false,
    }
}

fn stays(f: &Func, loose: &[bool; REGS], inst: Inst, list: &mut Regs) -> bool
    requires { Sized f.now × InstFits f.now inst × Room list.old }
    ensures room { Room list.new }
    ensures fate { T result → Fate (loose_at loose.now) (line_of f.now inst) (line_of f.now inst) }
{
    if let Some(it) = of_line(inst) {
        return suits(f, loose, inst, it);
    }
    rows::list_line(f, inst, list);
    are_firm(loose, list)
}

/// The line that may stand for this one.
fn fate(f: &Func, loose: &[bool; REGS], inst: Inst, list: &mut Regs) -> Option<Inst>
    requires { Sized f.now × InstFits f.now inst × Room list.old }
    ensures room { Room list.new }
    ensures row { IfSome result (Row f.now (loose_at loose.now) inst) }
{
    if let Some(line) = turned(f, loose, inst) {
        return Some(line);
    }
    if stays(f, loose, inst, list) {
        Some(inst)
    } else {
        None
    }
}

/// Writes each row's new line to the same row of `spare`. Returns whether all have one.
fn plan(f: &Func, loose: &[bool; REGS], spare: &mut Func) -> bool
    requires { Good f.now × Sized spare.old }
    ensures sized { Sized spare.new }
    ensures planned { T result → Planned f.now (loose_at loose.now) spare.new f.now.ninsts }
{
    let mut list = Regs::new();
    for row in 0..f.ninsts {
        let Some(line) = fate(f, loose, rows::line(f, row), &mut list) else {
            return false;
        };
        rows::set_line(spare, row, line);
    }
    true
}

fn end_suits(f: &Func, loose: &[bool; REGS], b: usize, list: &mut Regs) -> bool
    requires { Good f.now × (b < f.now.nblocks) × Room list.old }
    ensures room { Room list.new }
    ensures ends { T result → Ends (loose_at loose.now) (end_of f.now (block_row f.now b).term) }
{
    if let Term::Branch { test, .. } = rows::end(f, b) {
        let whole = of_test(test);
        return !is_loose(loose, whole.a) && !is_loose(loose, whole.b);
    }
    rows::list_end(f, b, list);
    are_firm(loose, list)
}

fn ends_suit(f: &Func, loose: &[bool; REGS]) -> bool
    requires { Good f.now }
    ensures { T result → AllEnd f.now (loose_at loose.now) f.now.nblocks }
{
    let mut list = Regs::new();
    for b in 0..f.nblocks {
        if !end_suits(f, loose, b, &mut list) {
            return false;
        }
    }
    true
}

fn take_rows(f: &mut Func, _loose: &[bool; REGS], spare: &Func)
    requires {
        Good f.old
        × Sized spare.now
        × Planned f.old (loose_at _loose.now) spare.now f.old.ninsts
        × AllEnd f.old (loose_at _loose.now) f.old.nblocks
    }
    ensures { Kept_ f.old f.new × SameEdges f.old f.new }
{
    for row in 0..f.ninsts {
        rows::set_line(f, row, spare.insts[row]);
    }
}

pub fn loosen(f: &mut Func, spare: &mut Func, t: &mut Tables)
    requires { Good f.old × Sized spare.old }
    ensures { Kept_ f.old f.new × SameEdges f.old f.new × Sized spare.new }
{
    if search::find(f, t) && ends_suit(f, &t.loose) && plan(f, &t.loose, spare) {
        take_rows(f, &t.loose, spare);
    }
}
