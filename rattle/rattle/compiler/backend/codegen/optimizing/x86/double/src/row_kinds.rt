// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a row reads, writes and touches, as the search for pairs sees it.

use crate::walk::alone::is_zeroing;
use machine::Vreg;
use wide_low::Loc;
use wide_x64_low::Inst;
use x64::{Long, Op, Xm};

pub fn touches_memory(inst: Inst) -> bool {
    match inst {
        Inst::Op { op } => match op {
            Op::Vector {
                src: Xm::Xmm { .. },
                ..
            }
            | Op::MixLanes {
                src: Xm::Xmm { .. },
                ..
            }
            | Op::ShiftLanes { .. }
            | Op::Pshufd { .. }
            | Op::Movaps { .. }
            | Op::Long {
                op: Long::Insert { .. } | Long::Signs { .. },
            }
            | Op::Signs { .. }
            | Op::Lea { .. }
            | Op::Prefetch { .. }
            | Op::Const { .. }
            | Op::ToXmm { .. }
            | Op::FromXmm { .. } => false,
            _ => true,
        },
        Inst::Call { .. } => true,
        Inst::Move {
            dst: Loc::Out { .. },
            ..
        } => true,
        _ => false,
    }
}

pub fn may_store(inst: Inst) -> bool {
    match inst {
        Inst::Op {
            op: Op::VecLoad { .. },
        }
        | Inst::Op {
            op: Op::FloatLoad { .. },
        }
        | Inst::Op { op: Op::Mov { .. } }
        | Inst::Op {
            op: Op::Movzx { .. },
        } => false,
        _ => touches_memory(inst),
    }
}

pub fn vector_dst(inst: Inst) -> Option<Vreg> {
    match inst {
        Inst::Op { op } => match op {
            Op::Vector { dst, .. }
            | Op::MixLanes { dst, .. }
            | Op::VecLoad { dst, .. }
            | Op::ShiftLanes { dst, .. }
            | Op::Movaps { dst, .. }
            | Op::Long {
                op: Long::Insert { dst, .. },
            }
            | Op::Pshufd { dst, .. } => Some(dst),
            _ => None,
        },
        Inst::Move {
            dst: Loc::Xmm { xmm },
            ..
        }
        | Inst::Havoc {
            dst: Loc::Xmm { xmm },
        } => Some(xmm),
        _ => None,
    }
}

/// The source of a row with one vector source.
pub fn vector_src(inst: Inst) -> Option<Vreg> {
    match inst {
        Inst::Op { op } => match op {
            Op::VecStore { src, .. } | Op::ShiftLanes { src, .. } | Op::Pshufd { src, .. } => {
                Some(src)
            }
            _ => None,
        },
        Inst::Move {
            src: Loc::Xmm { xmm },
            ..
        } => Some(xmm),
        _ => None,
    }
}

/// Whether the row runs in both functions, whatever is paired.
pub fn stays(inst: Inst) -> bool {
    match inst {
        Inst::Op {
            op: Op::Movaps { .. },
        } => true,
        _ => false,
    }
}

/// Whether the row is a common one that names no vector register.
pub fn is_on_words(inst: &Inst) -> bool {
    match *inst {
        Inst::Op {
            op: Op::Mov { .. }
            | Op::Const { .. }
            | Op::Store { .. }
            | Op::StoreImm { .. }
            | Op::Movzx { .. }
            | Op::Lea { .. }
            | Op::Alu { .. }
            | Op::AluTo { .. }
            | Op::AluImm { .. }
            | Op::Test { .. }
            | Op::Shift { .. }
            | Op::Set { .. }
            | Op::Cmov { .. },
        }
        | Inst::Move {
            dst: Loc::Gpr { .. },
            ..
        }
        | Inst::Move {
            src: Loc::Gpr { .. },
            ..
        }
        | Inst::Havoc {
            dst: Loc::Gpr { .. },
        }
        | Inst::Address { .. }
        | Inst::Nop => true,
        _ => false,
    }
}

pub fn is_havoc(inst: Inst) -> bool {
    match inst {
        Inst::Havoc { .. } => true,
        _ => false,
    }
}

/// Whether the row makes its register 0, whatever it held.
pub fn clears(inst: Inst) -> bool {
    match inst {
        Inst::Op {
            op: Op::Vector {
                by,
                dst,
                first,
                src: Xm::Xmm { xmm },
            },
        } => dst.n == first.n && is_zeroing(by, first, xmm),
        _ => false,
    }
}
