// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A block that is a loop, read as rows: which row writes a register, and what counts the turns.

ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.Shape use Shaped };
ghost { from Rattle.mid_func.specs.Filled use Room };
ghost {
  from Rattle.vector.specs.View use
    Alike, Finds, InPlace, InTable, Turned, Writer, WriterFrom, carried_of, is_w32, line_taken,
    row_at, row_of, rows_of, written_by
};
ghost { from Rattle.vector_theory.specs.Turns use Carried };

use crate::rows::zips;
use crate::sums::totals::WORDS;
use ids::{Label, Run};
use machine::{Size, Width};
use mid::{BinOp, Cond, Func, Inst, LaneOp, Operand, Reg, Term, Test, UnOp};
use mid_func::operand::{reg, same};
use mid_func::regs;
use mid_func::regs::Regs;
use support::word;

/// The most rows that a turn may have. A longer block stays as it is.
pub const ROWS: usize = 512;

/// The most rows that a wide loop takes. A search for one leaves longer blocks alone.
const MAX_WIDE_ROWS: usize = 128;

/// The most rows of a turn that a pass takes.
pub fn most_rows(holds: bool) -> usize
    ensures { result ≤ 512 }
{
    if holds { ROWS } else { MAX_WIDE_ROWS }
}

/// The block repeats while `count` stands to `end` as `cond` says.
#[derive(Clone, Copy)]
pub struct Turn {
    pub head: Label,
    pub exit: Label,
    pub insts: Run,
    pub cond: Cond,
    pub w: Width,
    pub count: Reg,
    pub end: Operand,
}

fn is_w32(w: Width) -> bool
    ensures { result ≡ is_w32 w }
{
    match w {
        Width::W32 => true,
        Width::W8 | Width::W16 | Width::W64 => false,
    }
}

/// Whether a turn may have this line on lanes: the form that `simplify` gives an operation on `f32`
/// to run it early. A turn's lane holds the line's low lane.
pub fn takes_line(op: LaneOp, w: Width) -> bool
    ensures { result ≡ line_taken op w }
{
    match op {
        LaneOp::Float { .. }
        | LaneOp::Each {
            op: BinOp::Xor | BinOp::And,
        } => is_w32(w),
        _ => false,
    }
}

/// The register that a row of a turn writes. A row of another kind has none.
pub fn written(inst: Inst) -> Option<Reg>
    ensures { result ≡ written_by inst }
{
    match inst {
        Inst::Move { dst, .. }
        | Inst::Bin { dst, .. }
        | Inst::Div { dst, .. }
        | Inst::Un { dst, .. }
        | Inst::Zext { dst, .. }
        | Inst::Sext { dst, .. }
        | Inst::AssumeFits { dst, .. }
        | Inst::AssumeIs { dst, .. }
        | Inst::Set { dst, .. }
        | Inst::Select { dst, .. }
        | Inst::Lea { dst, .. }
        | Inst::Load { dst, .. }
        | Inst::FloatBin { dst, .. }
        | Inst::FloatNeg { dst, .. }
        | Inst::FloatToFloat { dst, .. }
        | Inst::FloatToInt { dst, .. }
        | Inst::Lanes { dst, .. }
        | Inst::Address { dst, .. }
        | Inst::Three { dst, .. }
        | Inst::Block { dst, .. }
        | Inst::IntToFloat { dst, .. } => Some(dst),
        _ => None,
    }
}

impl Turn {
    pub fn len(&self) -> usize
        ensures { result ≡ self.now.insts.len }
    {
        self.insts.len as usize
    }

    pub fn row(&self, f: &Func, row: usize) -> Inst
        requires { InTable f.now self.now × (row < self.now.insts.len) }
        ensures { result ≡ row_at f.now self.now row }
    {
        f.insts[self.insts.first as usize + row]
    }

    /// Whether a row writes the register by adding a number to what a carried row takes, as a
    /// counter's is.
    fn is_stepped(&self, f: &Func, r: Reg) -> bool
        requires { InTable f.now self.now }
    {
        let Some(row) = self.writer(f, r) else {
            return false;
        };
        let Inst::Bin {
            op: BinOp::Add,
            lhs,
            rhs: Operand::Imm { .. },
            ..
        } = self.row(f, row)
        else {
            return false;
        };
        let Operand::Reg { reg } = self.origin(f, lhs) else {
            return false;
        };
        let Some(from) = self.writer(f, reg) else {
            return false;
        };
        self.carried(f, from).is_some()
    }

    /// The first row from `from` on that writes the register.
    pub fn writer_from(&self, f: &Func, r: Reg, from: usize) -> Option<usize>
        requires { InTable f.now self.now }
        ensures { WriterFrom f.now self.now r from result }
    {
        for row in from..self.len() {
            if let Some(dst) = written(self.row(f, row)) {
                if dst.id == r.id {
                    return Some(row);
                }
            }
        }
        None
    }

    pub fn writer(&self, f: &Func, r: Reg) -> Option<usize>
        requires { InTable f.now self.now }
        ensures { Writer f.now self.now r result }
    {
        self.writer_from(f, r, 0)
    }

    /// The register that the row takes from the turn before, if it is such a move.
    pub fn carried(&self, f: &Func, row: usize) -> Option<Reg>
        requires { InTable f.now self.now × (row < self.now.insts.len) }
        ensures { result ≡ carried_of (row_of f.now self.now row) }
    {
        if let Inst::Move {
            src: Operand::Reg { reg },
            ..
        } = self.row(f, row)
        {
            if let Some(_) = self.writer_from(f, reg, row + 1) {
                return Some(reg);
            }
        }
        None
    }

    /// Where the operand's value first stood in this turn: moves and assumptions pass it on.
    pub fn origin(&self, f: &Func, a: Operand) -> Operand
        requires { InTable f.now self.now }
        ensures { Alike f.now self.now result a }
    {
        let mut now = a;
        let mut row = self.len();
        while row > 0 {
            row -= 1;
            match self.row(f, row) {
                Inst::Move { dst, src } if same(now, reg(dst)) => {
                    if let None = self.carried(f, row) {
                        now = src;
                    }
                }
                Inst::AssumeFits { dst, src, .. } if same(now, reg(dst)) => now = reg(src),
                _ => {}
            }
        }
        now
    }

    /// Whether a row takes the register from the turn before.
    pub fn is_carried(&self, f: &Func, r: Reg) -> bool
        requires { InTable f.now self.now }
        ensures {
            (result ≡ true → Carried (rows_of f.now self.now) r.id)
            × (result ≡ false → ¬ Carried (rows_of f.now self.now) r.id)
        }
    {
        for row in 0..self.len() {
            if let Some(phi) = self.carried(f, row) {
                if phi.id == r.id {
                    return true;
                }
            }
        }
        false
    }

    /// Whether the row writes a register of its own, and reads only what is written before it,
    /// unless it takes a register from the turn before.
    fn is_in_order(&self, f: &Func, row: usize, list: &mut Regs) -> bool
        requires { InTable f.now self.now × (row < self.now.insts.len) × Room list.old }
        ensures { Room list.new × (result ≡ true → InPlace f.now self.now row) }
    {
        let inst = self.row(f, row);
        match written(inst) {
            Some(dst) => {
                if let Some(_) = self.writer_from(f, dst, row + 1) {
                    return false;
                }
            }
            None => match inst {
                Inst::Nop | Inst::Store { .. } => {}
                _ => return false,
            },
        }
        if let Some(_) = self.carried(f, row) {
            return true;
        }
        regs::reads(f, &inst, list);
        for k in 0..list.len {
            if let Some(_) = self.writer_from(f, list.regs[k], row) {
                return false;
            }
        }
        true
    }
}

/// The condition with its operands the other way round.
fn swapped(cond: Cond) -> Cond
    ensures { Turned cond result }
{
    match cond {
        Cond::Eq | Cond::Ne => cond,
        Cond::Ult => Cond::Ugt,
        Cond::Ule => Cond::Uge,
        Cond::Ugt => Cond::Ult,
        Cond::Uge => Cond::Ule,
        Cond::Slt => Cond::Sgt,
        Cond::Sle => Cond::Sge,
        Cond::Sgt => Cond::Slt,
        Cond::Sge => Cond::Sle,
    }
}

/// Whether the loop seems to take enough turns to fill a word with bytes, but not a register. One
/// that ends below 8 is likely to count down, from any height.
pub fn is_short(t: &Turn) -> bool {
    match t.end {
        Operand::Imm { bits } => 8 <= bits && bits < 8 * WORDS as u64,
        Operand::Reg { .. } => false,
    }
}

/// Whether a division by the operand may trap: at 0, or at -1 where it is signed.
fn may_trap(s: Size, by: Operand) -> bool {
    let Operand::Imm { bits } = by else {
        return true;
    };
    let w = word::width_of(s);
    word::low(w, bits) == 0 || word::low(w, bits) == word::mask(w)
}

/// Whether a wide loop may take the turn: it has none of the rows that only a copy takes. A wide
/// loop writes only the rows whose results it needs, so it would lose a prefetch, or a division
/// that is there to trap.
pub fn is_plain(f: &Func, t: &Turn) -> bool
    requires { InTable f.now t.now }
{
    for row in 0..t.len() {
        match t.row(f, row) {
            Inst::Lanes { op, w, .. } => {
                if !zips::keeps_word(op, w) && zips::halves(op, w).is_none() {
                    return false;
                }
            }
            Inst::Div { s, rhs, .. } => {
                if may_trap(s, rhs) {
                    return false;
                }
            }
            Inst::Address { .. }
            | Inst::Un {
                op: UnOp::Prefetch,
                ..
            } => return false,
            _ => {}
        }
    }
    true
}

/// The block as a turn, if it repeats on a test of a register.
pub fn find(f: &Func, head: Label, list: &mut Regs, most: usize) -> Option<Turn>
    requires {
        Sized f.now × Shaped f.now × (head.id < f.now.nblocks) × Room list.old × (most ≤ 512)
    }
    ensures { Room list.new × Finds f.now head result }
{
    let block = &f.blocks[head.id as usize];
    let Term::Branch {
        test: Test::Int { cond, w, lhs, rhs },
        yes,
        no: exit,
    } = block.term
    else {
        return None;
    };
    if yes.id != head.id || exit.id == head.id || block.insts.len as usize > most {
        return None;
    }
    let Operand::Reg { reg: count } = lhs else {
        return None;
    };
    let mut turn = Turn {
        head,
        exit,
        insts: block.insts,
        cond,
        w,
        count,
        end: rhs,
    };
    if let Operand::Reg { reg: other } = rhs {
        if turn.writer(f, other).is_some() {
            if !turn.is_stepped(f, count) {
                turn.cond = swapped(cond);
                turn.count = other;
                turn.end = lhs;
            }
        }
    }
    for row in 0..turn.len() {
        if !turn.is_in_order(f, row, list) {
            return None;
        }
    }
    Some(turn)
}
