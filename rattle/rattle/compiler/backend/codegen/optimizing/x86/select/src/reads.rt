// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How much of the flags the code reads before it writes them.

ghost { from Rattle.wide_low.specs.Grown use Sized };
ghost { from Rattle.wide_low.specs.TheConstants use BLOCKS };
ghost {
  from Rattle.x64_select.specs.Flags use BlockIn, FlagsRead, KeepsFlags, end_at, reads_of, rows_from
};
ghost { from Rattle.x64_select_theory.specs.Lemmas.SweepRules use CarryAlone };
ghost {
  from Rattle.x64_select_theory.specs.Swept use
    Covers, alu_reads, end_reads, inst_reads, most as most_of, nothing, read_by, reads, these,
    unary_reads
};
ghost { from RattleLemmas.Tests use Passes as T };

use ids::Label;
use wide_x64_low::{Func, Inst, Term};
use x64::{AluOp, Cond, Op, ThreeOp, UnaryOp};

/// CF, ZF, SF, and the rest, which are OF and PF.
#[derive(Clone, Copy)]
pub struct Reads {
    pub carry: bool,
    pub zero: bool,
    pub sign: bool,
    pub rest: bool,
}

pub const NOTHING: Reads = Reads {
    carry: false,
    zero: false,
    sign: false,
    rest: false,
};

pub const ALL: Reads = Reads {
    carry: true,
    zero: true,
    sign: true,
    rest: true,
};

impl Reads {
    pub fn is_nothing(self) -> bool
        ensures { T result → reads_of self ≡ nothing }
    {
        !(self.carry | self.zero | self.sign | self.rest)
    }

    pub fn is_within_carry(self) -> bool
        ensures { T result → CarryAlone (reads_of self) }
    {
        !(self.zero | self.sign | self.rest)
    }

    pub fn most(self, b: Reads) -> Reads
        ensures { reads_of result ≡ most_of (reads_of self) (reads_of b) }
    {
        Reads {
            carry: self.carry | b.carry,
            zero: self.zero | b.zero,
            sign: self.sign | b.sign,
            rest: self.rest | b.rest,
        }
    }

    pub fn covers(self, b: Reads) -> bool
        ensures { T result → Covers (reads_of self) (reads_of b) }
    {
        (self.carry | !b.carry)
            & (self.zero | !b.zero)
            & (self.sign | !b.sign)
            & (self.rest | !b.rest)
    }
}

fn read_by(cond: Cond) -> Reads
    ensures { reads_of result ≡ read_by cond }
{
    let (carry, zero, sign, rest) = match cond {
        Cond::O => (false, false, false, true),
        Cond::No => (false, false, false, true),
        Cond::B => (true, false, false, false),
        Cond::Ae => (true, false, false, false),
        Cond::E => (false, true, false, false),
        Cond::Ne => (false, true, false, false),
        Cond::Be => (true, true, false, false),
        Cond::A => (true, true, false, false),
        Cond::S => (false, false, true, false),
        Cond::Ns => (false, false, true, false),
        Cond::P => (false, false, false, true),
        Cond::Np => (false, false, false, true),
        Cond::L => (false, false, true, true),
        Cond::Ge => (false, false, true, true),
        Cond::Le => (false, true, true, true),
        Cond::G => (false, true, true, true),
    };
    Reads {
        carry,
        zero,
        sign,
        rest,
    }
}

pub fn writes_flags<level l>(op: Op) -> bool
    logic l
    ensures { (T (not result) → KeepsFlags op) × FlagsRead {l} op result }
{
    match op {
        Op::Alu { .. }
        | Op::AluTo { .. }
        | Op::AluImm { .. }
        | Op::Test { .. }
        | Op::Shift { .. }
        | Op::ShiftCl { .. }
        | Op::Imul { .. }
        | Op::ImulImm { .. }
        | Op::Wide { .. }
        | Op::Bits { .. }
        | Op::Ucomis { .. }
        | Op::TestImm { .. }
        | Op::Bit { .. } => true,
        Op::Three { op, .. } => op == ThreeOp::Andn,
        Op::Unary { op, .. } => op != UnaryOp::Not && op != UnaryOp::Swap,
        Op::Mov { .. }
        | Op::Const { .. }
        | Op::Store { .. }
        | Op::StoreImm { .. }
        | Op::Lea { .. }
        | Op::Movzx { .. }
        | Op::Movsx { .. }
        | Op::Movsxd { .. }
        | Op::Long { .. }
        | Op::Rorx { .. }
        | Op::Mulx { .. }
        | Op::Cdq { .. }
        | Op::Set { .. }
        | Op::Cmov { .. }
        | Op::ToXmm { .. }
        | Op::FromXmm { .. }
        | Op::FloatLoad { .. }
        | Op::FloatStore { .. }
        | Op::VecLoad { .. }
        | Op::VecStore { .. }
        | Op::Movaps { .. }
        | Op::FloatArith { .. }
        | Op::Fma { .. }
        | Op::IntToFloat { .. }
        | Op::FloatToInt { .. }
        | Op::FloatToFloat { .. }
        | Op::Vector { .. }
        | Op::ShiftLanes { .. }
        | Op::Pshufd { .. }
        | Op::Signs { .. }
        | Op::MixLanes { .. }
        | Op::Prefetch { .. } => false,
    }
}

fn carry_if(carry: bool) -> Reads
    ensures { reads_of result ≡ these carry false false false }
{
    Reads {
        carry,
        zero: false,
        sign: false,
        rest: false,
    }
}

fn carry_in(op: AluOp) -> Reads
    ensures { reads_of result ≡ alu_reads op }
{
    carry_if((op == AluOp::Adc) | (op == AluOp::Sbb))
}

/// `inc` and `dec` leave CF.
fn before_unary(op: UnaryOp, next: Reads) -> Reads
    ensures { reads_of result ≡ unary_reads op (reads_of next) }
{
    match op {
        UnaryOp::Not => next,
        UnaryOp::Swap => next,
        UnaryOp::Neg => NOTHING,
        UnaryOp::Inc => carry_if(next.carry),
        UnaryOp::Dec => carry_if(next.carry),
    }
}

/// What is read from before the instruction on, where `next` is read after it. A shift by 0 leaves
/// the flags.
#[inline(always)]
pub fn before(inst: &Inst, next: Reads) -> Reads
    ensures { reads_of result ≡ inst_reads inst.now (reads_of next) }
{
    match *inst {
        Inst::Nop | Inst::Move { .. } | Inst::Havoc { .. } | Inst::Address { .. } => next,
        Inst::Call { .. } => NOTHING,
        Inst::Op { op } => match op {
            Op::Set { cond, .. } => read_by(cond).most(next),
            Op::Cmov { cond, .. } => read_by(cond).most(next),
            Op::Alu { op, .. } => carry_in(op),
            Op::AluTo { op, .. } => carry_in(op),
            Op::AluImm { op, .. } => carry_in(op),
            Op::Unary { op, .. } => before_unary(op, next),
            Op::Shift { .. } => next,
            Op::ShiftCl { .. } => next,
            _ => if writes_flags(op) { NOTHING } else { next },
        },
    }
}

pub fn at_end(f: &Func, label: Label) -> Reads
    requires { Sized f.now × (label.id < BLOCKS) }
    ensures { reads_of result ≡ end_reads (end_at f.now label.id) }
{
    match f.blocks[label.id as usize].term {
        Term::Jcc { cond, .. } => read_by(cond),
        Term::JccEither { first, second, .. } => read_by(first).most(read_by(second)),
        Term::Jmp { .. } | Term::Table { .. } | Term::Ret | Term::Trap => NOTHING,
    }
}

/// What the block reads of the flags from `first` on, until they are written again.
pub fn flags_read(f: &Func, label: Label, first: u32) -> Reads
    requires { Sized f.now × BlockIn f.now label.id }
    ensures {
        Covers (reads_of result) (reads (rows_from f.now label.id first) (end_at f.now label.id))
    }
{
    let insts = f.blocks[label.id as usize].insts;
    let mut reads = NOTHING;
    for row in first..insts.first + insts.len {
        let inst = &f.insts[row as usize];
        let own = before(inst, NOTHING);
        reads = reads.most(own);
        if own.covers(before(inst, ALL)) {
            return reads;
        }
    }
    reads.most(at_end(f, label))
}
