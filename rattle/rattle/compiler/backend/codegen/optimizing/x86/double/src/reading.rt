// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a row of a function reads, writes and copies, and what a block holds.

use ids::{Run, Signatures};
use low_func::regs::Locs;
use low_func::{regs, shape};
use machine::Vreg;
use support::run;
use wide_low::{BLOCKS, Loc};
use wide_x64_low::{Func, Inst};
use x64::Op;
use x64_machine::X64;

pub fn insts_of(f: &Func, b: usize) -> Run {
    if b < BLOCKS {
        f.blocks[b].insts
    } else {
        run::EMPTY
    }
}

pub fn depth_of(f: &Func, b: usize) -> u8 {
    if b < BLOCKS { f.blocks[b].depth } else { 0 }
}

pub fn reads_of(sigs: &Signatures, inst: &Inst, out: &mut Locs) {
    if shape::inst_fits(sigs, inst) {
        regs::reads::<X64>(sigs, inst, out);
    } else {
        out.len = 0;
    }
}

pub fn writes_of(sigs: &Signatures, inst: &Inst, out: &mut Locs) {
    if shape::inst_fits(sigs, inst) {
        regs::writes::<X64>(sigs, inst, out);
    } else {
        out.len = 0;
    }
}

/// The register that the row copies, whole or by a shuffle.
pub fn source_of(inst: Inst) -> Option<Vreg> {
    match inst {
        Inst::Op {
            op: Op::Pshufd { src, .. },
        } => Some(src),
        Inst::Move {
            src: Loc::Xmm { xmm },
            ..
        } => Some(xmm),
        _ => None,
    }
}
