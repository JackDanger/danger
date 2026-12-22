// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Drops the lines that make a vector which nothing reads.

ghost { from Rattle.wide_low.specs.Grown use Sized };

use crate::reading::reads_of;
use crate::row_kinds::clears;
use crate::{NO_LOC, Tables, put, read};
use ids::Signatures;
use machine::Vreg;
use wide_low::Loc;
use wide_x64_low::{FIRST_VIRTUAL, Func, Inst};
use x64::{Long, Op, Xm};
use x64_halves::Seat;
use x64_support::is_unary;

/// How often the line names its own register in place of a source that it does not need.
fn names_itself(inst: Inst) -> u32 {
    match inst {
        _ if clears(inst) => 2,
        Inst::Op {
            op: Op::Vector { by, dst, first, .. },
        } => (is_unary(by) && dst.n == first.n) as u32,
        _ => 0,
    }
}

impl Tables {
    /// Counts the reads of each vector register in `parents`.
    fn count_reads(&mut self, sigs: &Signatures, out: &Func) {
        for r in 0..out.nxmms {
            put(&mut self.parents, r as usize, 0);
        }
        for row in 0..out.ninsts {
            reads_of(sigs, &read(&out.insts, row, Inst::Nop), &mut self.a);
            for k in 0..self.a.len {
                if let Loc::Xmm { xmm } = read(&self.a.locs, k, NO_LOC) {
                    let n = read(&self.parents, xmm.n as usize, 0);
                    put(&mut self.parents, xmm.n as usize, n.saturating_add(1));
                }
            }
        }
    }

    /// Whether a later block or a fact needs the register, with nothing left to read it.
    pub fn stands(&self, x: Vreg) -> bool {
        match read(&self.check.seats.of, x.n as usize, Seat::New) {
            Seat::New => false,
            Seat::Twice { .. } => true,
            _ => !read(&self.check.seats.local, x.n as usize, true),
        }
    }

    /// A move that reads a shuffle and only has to stand, before the broadcast that makes its twin,
    /// reads the twin instead. Allocation drops it, and the shuffle goes unread.
    fn takes_from_twin(&mut self, out: &mut Func, row: usize) -> bool
        requires { Sized out.old }
        ensures { Sized out.new }
    {
        let Inst::Move {
            dst: Loc::Xmm { xmm: dst },
            src: Loc::Xmm { xmm: src },
        } = read(&out.insts, row, Inst::Nop)
        else {
            return false;
        };
        let next = read(&out.insts, row.saturating_add(1), Inst::Nop);
        let Inst::Op {
            op: Op::Long {
                op: Long::Broadcast { dst: twin, .. },
            },
        } = next
        else {
            return false;
        };
        if !self.stands(dst) || read(&self.twice, dst.n as usize, 0) != twin.n {
            return false;
        }
        let n = read(&self.parents, src.n as usize, 1);
        put(&mut self.parents, src.n as usize, n.saturating_sub(1));
        put(&mut out.insts, row, next);
        let copy = Inst::Move {
            dst: Loc::Xmm { xmm: dst },
            src: Loc::Xmm { xmm: twin },
        };
        put(&mut out.insts, row.saturating_add(1), copy);
        true
    }

    /// Drops each line that only makes a vector which nothing reads.
    pub fn drop_unread(&mut self, sigs: &Signatures, out: &mut Func)
        requires { Sized out.old }
        ensures { Sized out.new }
    {
        self.count_reads(sigs, out);
        for back in 0..out.ninsts {
            let row = out.ninsts.saturating_sub(back).saturating_sub(1);
            let inst = read(&out.insts, row, Inst::Nop);
            let made = match inst {
                Inst::Op {
                    op: Op::Long {
                        op: Long::Insert { dst, .. }
                        | Long::Extract { dst, .. }
                        | Long::Broadcast { dst, .. }
                        | Long::Grow { dst, .. }
                        | Long::Widen { dst, .. }
                        | Long::Vector { dst, .. },
                    }
                    | Op::VecLoad { dst, .. }
                    | Op::Pshufd { dst, .. }
                    | Op::Vector {
                        dst,
                        src: Xm::Xmm { .. },
                        ..
                    },
                }
                | Inst::Move {
                    dst: Loc::Xmm { xmm: dst },
                    ..
                } => dst,
                _ => continue,
            };
            if read(&self.parents, made.n as usize, 1) == 0 && self.takes_from_twin(out, row) {
                continue;
            }
            if made.n >= FIRST_VIRTUAL
                && !self.stands(made)
                && read(&self.parents, made.n as usize, 1) == names_itself(inst)
            {
                put(&mut out.insts, row, Inst::Nop);
                reads_of(sigs, &inst, &mut self.a);
                for k in 0..self.a.len {
                    if let Loc::Xmm { xmm } = read(&self.a.locs, k, NO_LOC) {
                        let n = read(&self.parents, xmm.n as usize, 1);
                        put(&mut self.parents, xmm.n as usize, n.saturating_sub(1));
                    }
                }
            }
        }
    }
}
