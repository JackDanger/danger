// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lets an operation read memory itself, where it is the only reader of a load just before it.

ghost { from Rattle.wide_low.specs.Grown use Sized };

use crate::reading::{depth_of, insts_of};
use crate::{Tables, at_row, put, read};
use machine::Vreg;
use wide_low::Loc;
use wide_x64_low::{FIRST_VIRTUAL, Func, Inst};
use x64::{Long, Mem, Op, Xm};
use x64_support::changes_size;

/// How many lines after a load are searched for its reader.
const MAX_AHEAD: usize = 16;

/// A load of 128 bits, or of 256.
#[derive(Clone, Copy)]
struct Load {
    dst: Vreg,
    mem: Mem,
    long: bool,
}

fn load_of(inst: Inst) -> Option<Load> {
    match inst {
        Inst::Op {
            op: Op::VecLoad { dst, src },
        } => Some(Load {
            dst,
            mem: src,
            long: false,
        }),
        Inst::Op {
            op: Op::Long {
                op: Long::Load { dst, src },
            },
        } => Some(Load {
            dst,
            mem: src,
            long: true,
        }),
        _ => None,
    }
}

impl Load {
    fn is_in(self, src: Xm) -> bool {
        match src {
            Xm::Xmm { xmm } => xmm.n == self.dst.n,
            Xm::Mem { .. } => false,
        }
    }

    /// The operation on 256 bits with the load in it, if its last operand is what was loaded.
    fn into_long(self, op: Long) -> Option<Long> {
        let mem = Xm::Mem { mem: self.mem };
        match op {
            Long::Vector {
                by,
                dst,
                first,
                src,
            } if self.long && self.is_in(src) => Some(Long::Vector {
                by,
                dst,
                first,
                src: mem,
            }),
            Long::Mix { f, dst, first, src } if self.long && self.is_in(src) => Some(Long::Mix {
                f,
                dst,
                first,
                src: mem,
            }),
            Long::Widen {
                signed,
                from,
                dst,
                src,
            } if !self.long && self.is_in(src) => Some(Long::Widen {
                signed,
                from,
                dst,
                src: mem,
            }),
            _ => None,
        }
    }

    fn into(self, inst: Inst) -> Option<Inst> {
        let Inst::Op { op } = inst else {
            return None;
        };
        let op = match op {
            Op::Long { op } => Op::Long {
                op: self.into_long(op)?,
            },
            Op::Vector {
                by,
                dst,
                first,
                src,
            } if !self.long && self.is_in(src) && !changes_size(by) => Op::Vector {
                by,
                dst,
                first,
                src: Xm::Mem { mem: self.mem },
            },
            _ => return None,
        };
        Some(Inst::Op { op })
    }
}

/// Whether the line writes a vector register and nothing else, so that the check keeps its loads.
fn only_makes_vector(inst: Inst) -> bool {
    match inst {
        Inst::Nop => true,
        Inst::Move {
            dst: Loc::Xmm { .. },
            src: Loc::Xmm { .. },
        } => true,
        Inst::Op { op } => match op {
            Op::Long { op } => !matches!(op, Long::Store { .. } | Long::Signs { .. }),
            Op::VecLoad { .. }
            | Op::Vector { .. }
            | Op::ShiftLanes { .. }
            | Op::Pshufd { .. }
            | Op::MixLanes { .. } => true,
            _ => false,
        },
        _ => false,
    }
}

/// The row of the line that may take the load in, and that line with it.
fn reader(f: &Func, load: Load, row: usize, end: usize) -> Option<(usize, Inst)> {
    for ahead in 1..MAX_AHEAD {
        let at = row.saturating_add(ahead);
        let inst = at_row(f, at);
        if at >= end || !only_makes_vector(inst) {
            return None;
        }
        if let Some(both) = load.into(inst) {
            return Some((at, both));
        }
    }
    None
}

/// Whether a loop has such a load, which makes the pass worth running where no rows pair.
pub fn may_fold(f: &Func) -> bool {
    for b in 0..f.nblocks {
        let insts = insts_of(f, b);
        let end = insts.first as usize + insts.len as usize;
        if depth_of(f, b) == 0 {
            continue;
        }
        for row in insts.first as usize..end {
            if let Some(load) = load_of(at_row(f, row)) {
                if reader(f, load, row, end).is_some() {
                    return true;
                }
            }
        }
    }
    false
}

impl Tables {
    fn fold_at(&self, out: &mut Func, row: usize, end: usize)
        requires { Sized out.old }
        ensures { Sized out.new }
    {
        let Some(load) = load_of(at_row(out, row)) else {
            return;
        };
        let reads = read(&self.parents, load.dst.n as usize, 0);
        if load.dst.n < FIRST_VIRTUAL || reads != 1 || self.stands(load.dst) {
            return;
        }
        if let Some((at, both)) = reader(out, load, row, end) {
            put(&mut out.insts, at, both);
            put(&mut out.insts, row, Inst::Nop);
        }
    }

    /// After `drop_unread`, which counted the reads.
    pub fn fold_loads(&self, out: &mut Func)
        requires { Sized out.old }
        ensures { Sized out.new }
    {
        for b in 0..out.nblocks {
            let insts = insts_of(out, b);
            let end = insts.first as usize + insts.len as usize;
            for row in insts.first as usize..end {
                self.fold_at(out, row, end);
            }
        }
    }
}
