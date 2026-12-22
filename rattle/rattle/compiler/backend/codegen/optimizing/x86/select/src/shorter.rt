// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! After allocation, writes operations in shorter forms that differ only in flags which nothing
//! reads.

ghost { from Rattle.wide_low.specs.Grown use Sized };
ghost { from Rattle.wide_low.specs.TheConstants use BLOCKS };
ghost { from Rattle.x64.specs.Places use imm_val, imm_width };
ghost { from Rattle.x64.types use AluOp, Op-Type as Op };
ghost { from Rattle.x64_select.specs.Flags use BlockIn, SweptOr, no_block, reads_of, rows_from };
ghost {
  from Rattle.x64_select.specs.Shorter use Exits, InOrder, Settled, Shortened, ShorterSized, need_at
};
ghost { from Rattle.x64_select_theory.specs.Lemmas.SweepRules use Ends };
ghost { from Rattle.x64_select_theory.specs.Swept use Reads as SweptReads, Replaces, reads_to };
ghost { from RattleLemmas.Tests use Passes as T };
ghost { from RattleLemmas.Widths use bits };
ghost { from RattleLemmas.Words use low_part as low };
ghost { from native.List use get_or };

use crate::reads;
use crate::reads::Reads;
use ids::Label;
use machine::Width;
use support::run;
use wide_low::BLOCKS;
use wide_x64_low::{FIRST_VIRTUAL, Func, Inst, Term};
use x64::{AluOp, Imm, Op, Rm, UnaryOp};
use x64_support::imm_width;

/// For each block, what it may read of the flags that it starts with, and what is read from its end
/// on.
#[derive(Drop)]
pub struct Scratch {
    pub needs: [Reads; BLOCKS],
    pub exits: [Reads; BLOCKS],
}

impl Scratch {
    fn need(&self, to: Label) -> Reads
        requires { ShorterSized self.now }
        ensures { reads_of result ≡ need_at self.now.needs to.id }
    {
        if to.id as usize >= BLOCKS {
            return reads::ALL;
        }
        self.needs[to.id as usize]
    }
}

/// What the block's end and the blocks that it goes to read. The jump by a table writes the flags.
fn at_exit(f: &Func, s: &Scratch, label: Label) -> Reads
    requires { Sized f.now × ShorterSized s.now × (label.id < BLOCKS) }
    ensures { Exits f.now s.now.needs label.id (reads_of result) }
{
    let own = reads::at_end(f, label);
    match f.blocks[label.id as usize].term {
        Term::Jmp { to } => own.most(s.need(to)),
        Term::Jcc { yes, no, .. } => own.most(s.need(yes).most(s.need(no))),
        Term::JccEither { yes, no, .. } => own.most(s.need(yes).most(s.need(no))),
        Term::Table { .. } => own,
        Term::Ret => own,
        Term::Trap => own,
    }
}

fn at_entry(f: &Func, label: Label, exit: Reads) -> Reads
    requires { Sized f.now × BlockIn f.now label.id }
    ensures {
        reads_of result
        ≡ reads_to
            (reads_of exit)
            (rows_from f.now label.id (get_or f.now.blocks label.id no_block).insts.first)
    }
{
    let insts = f.blocks[label.id as usize].insts;
    let mut found = exit;
    let mut row = insts.first + insts.len;
    while row > insts.first {
        row -= 1;
        found = reads::before(&f.insts[row as usize], found);
    }
    found
}

fn search_once(f: &Func, s: &mut Scratch)
    requires { Sized f.now × InOrder f.now f.now.nblocks × ShorterSized s.old }
    ensures { ShorterSized s.new }
{
    let mut b = f.nblocks;
    while b > 0 {
        b -= 1;
        let label = Label { id: b as u32 };
        s.needs[b] = at_entry(f, label, at_exit(f, s, label));
    }
}

/// Flags pass through few blocks, and mostly forwards, so a round or two from the last block find
/// them. A round takes each flag back over one edge at least.
fn search(f: &Func, s: &mut Scratch) -> bool
    requires { Sized f.now × InOrder f.now f.now.nblocks × ShorterSized s.old }
    ensures { ShorterSized s.new × (T result → Settled f.now s.new f.now.nblocks) }
{
    for b in 0..f.nblocks {
        s.needs[b] = reads::NOTHING;
    }
    for counter in 0..f.nblocks {
        search_once(f, s);
        if is_settled(f, s) {
            return true;
        }
    }
    false
}

/// The check: each block's row covers what the block reads.
fn is_settled(f: &Func, s: &mut Scratch) -> bool
    requires { Sized f.now × InOrder f.now f.now.nblocks × ShorterSized s.old }
    ensures { ShorterSized s.new × (T result → Settled f.now s.new f.now.nblocks) }
{
    for b in 0..f.nblocks {
        let label = Label { id: b as u32 };
        let exit = at_exit(f, s, label);
        if !s.needs[b].covers(at_entry(f, label, exit)) {
            return false;
        }
        s.exits[b] = exit;
    }
    true
}

/// Whether the blocks' rows lie in order within the table.
fn is_in_order(f: &Func) -> bool
    requires { Sized f.now }
    ensures { T result → InOrder f.now f.now.nblocks }
{
    let mut end = 0;
    for b in 0..f.nblocks {
        let insts = f.blocks[b].insts;
        if insts.first < end || !run::within(insts, f.ninsts) {
            return false;
        }
        end = insts.first + insts.len;
    }
    true
}

/// Whether the constant is 1. Additions of 16 bits are left alone.
fn is_one(imm: Imm) -> bool
    ensures { T result → low (imm_width imm) (imm_val imm) ≡ 1 }
{
    match imm {
        Imm::I8 { bits } => bits == 1,
        Imm::I16 { .. } => false,
        Imm::I32 { bits } => bits == 1,
        Imm::I64 { value } => value == 1,
    }
}

/// The same for -1.
fn is_minus_one(imm: Imm) -> bool
    ensures {
        T result
        → (low (imm_width imm) (imm_val imm) ≡ 2 ^ bits (imm_width imm) - 1) × Ends (imm_width imm)
    }
{
    match imm {
        Imm::I8 { bits } => bits == 0xff,
        Imm::I16 { .. } => false,
        Imm::I32 { bits } => bits == 0xffff_ffff,
        Imm::I64 { value } => value == -1,
    }
}

/// The addition as `inc` or `dec` where it adds 1 or -1. They leave CF, so nothing may read it.
fn counted(dst: Rm, imm: Imm) -> Op
    ensures { (n : SweptReads) → n.carry ≡ false → Replaces (Op.AluImm AluOp.Add dst imm) result n }
{
    let w = imm_width(imm);
    if is_one(imm) {
        Op::Unary {
            op: UnaryOp::Inc,
            w,
            dst,
        }
    } else if is_minus_one(imm) {
        Op::Unary {
            op: UnaryOp::Dec,
            w,
            dst,
        }
    } else {
        Op::AluImm {
            op: AluOp::Add,
            dst,
            imm,
        }
    }
}

/// The shorter form, where `next` is what is read after the operation.
fn shorter(op: Op, next: Reads) -> Op
    ensures { Replaces op result (reads_of next) }
{
    match op {
        Op::Const { dst, value: 0 } if dst.n < FIRST_VIRTUAL && next.is_nothing() => Op::Alu {
            op: AluOp::Xor,
            w: Width::W32,
            dst,
            src: Rm::Reg { reg: dst },
        },
        Op::AluImm {
            op: AluOp::Add,
            dst,
            imm,
        } if !next.carry => counted(dst, imm),
        _ => op,
    }
}

fn block(f: &mut Func, label: Label, exit: Reads)
    requires { Sized f.old × BlockIn f.old label.id }
    ensures { Sized f.new × Shortened f.old f.new label.id (reads_of exit) }
{
    let insts = f.blocks[label.id as usize].insts;
    let mut next = exit;
    let mut row = insts.first + insts.len;
    while row > insts.first {
        row -= 1;
        let inst = f.insts[row as usize];
        if let Inst::Op { op } = inst {
            let op = shorter(op, next);
            f.insts[row as usize] = Inst::Op { op };
        }
        next = reads::before(&inst, next);
    }
}

pub fn shorten(f: &mut Func, s: &mut Scratch)
    requires { Sized f.old × ShorterSized s.old }
    ensures { Sized f.new × ShorterSized s.new × SweptOr f.old f.new }
{
    if !is_in_order(f) {
        return;
    }
    if !search(f, s) {
        return;
    }
    for b in 0..f.nblocks {
        block(f, Label { id: b as u32 }, s.exits[b]);
    }
}
