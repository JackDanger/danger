// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A call in line leaves its arguments in their registers, and so does an operation with a fixed
//! operand that it does not write. Moving each back to where it came from ends that value's life
//! there, so it may live in the fixed register.

ghost { from Rattle.register_alloc.specs.Input use Calls, Shaped };
ghost { from Rattle.register_alloc.specs.Ranges use Ranged };
ghost { from Rattle.wide_low.specs.Grown use Grew, Sized };

use crate::names::Names;
use crate::sweep::values::lists;
use crate::vregs::{Kind, VRegs};
use ids::Signatures;
use low_func::regs::Locs;
use low_func::target::{FuncOf, Machine};
use low_func::{build, regs, rows};
use wide_low::{Inst, Loc};

fn has_fixed_operands<O>(sigs: &Signatures, names: &Names, inst: &Inst<O>, nth: u32) -> bool {
    match *inst {
        Inst::Call { .. } => !regs::clobbers(sigs, inst),
        Inst::Op { .. } => names.span(nth).is_fixed,
        _ => false,
    }
}

fn is_argument(vs: &VRegs, dst: Loc, src: Loc) -> bool
    requires { Ranged vs.now }
{
    matches!(vs.kind_of(dst), Kind::Physical { .. })
        && matches!(vs.kind_of(src), Kind::Virtual { .. })
}

/// Whether the block lies in a loop, where a move is worth the trouble, and has such a line just
/// after a move.
pub fn has_any<M: Machine>(f: &FuncOf<M>, sigs: &Signatures, names: &Names, b: usize) -> bool
    requires { Shaped f.now × (b < f.now.nblocks) }
{
    let block = rows::block(f, b);
    if block.depth == 0 {
        return false;
    }
    let mut follows_move = false;
    for k in block.insts.first..block.insts.first + block.insts.len {
        let inst = rows::inst(f, k as usize);
        if follows_move && has_fixed_operands(sigs, names, inst, k) {
            return true;
        }
        follows_move = matches!(*inst, Inst::Move { .. });
    }
    false
}

/// If row `at` of block `b` is such a line, undoes the moves that lead up to it.
pub fn move_back<M: Machine>(
    f: &FuncOf<M>,
    sigs: &Signatures,
    vs: &VRegs,
    names: &Names,
    b: usize,
    at: u32,
    out: &mut FuncOf<M>,
)
    requires {
        Shaped f.now
        × (b < f.now.nblocks)
        × (at < f.now.ninsts)
        × Ranged vs.now
        × Sized out.old
        × Calls sigs.now f.now
    }
    ensures { Sized out.new × Grew out.old out.new }
{
    let block = rows::block(f, b);
    if block.depth == 0 || !has_fixed_operands(sigs, names, rows::inst(f, at as usize), at) {
        return;
    }
    let mut written = Locs::new();
    regs::writes::<M>(sigs, rows::inst(f, at as usize), &mut written);
    let mut k = at;
    while k > block.insts.first {
        k -= 1;
        let Inst::Move { dst, src } = *rows::inst(f, k as usize) else {
            return;
        };
        if !is_argument(vs, dst, src) {
            return;
        }
        if !lists(vs.files, &written, dst) {
            build::push(out, Inst::Move { dst: src, src: dst });
        }
    }
}
