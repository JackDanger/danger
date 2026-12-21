// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What has code, jump threading, and the size test for tail duplication.

ghost { from Rattle.block_order.specs.Shape use EndGoes, Shaped, Silent, Threads, self_move };
ghost { from Rattle.wide_low.specs.Edges use edge_at, edge_count };
ghost { from Rattle.wide_low.specs.Quiet use Quiet };
ghost { from RattleLemmas.Tests use Passes as T };

use ids::Label;
use low_func::{regs, rows};
use wide_low::{Func, Inst, Loc, Term};

/// The largest block of a loop that is copied in place of a jump to it.
const MAX_DUPLICATED: u32 = 3;

/// How many empty blocks a jump is threaded through.
const MAX_THREADED: u32 = 16;

pub fn is_self_move(dst: Loc, src: Loc) -> bool
    ensures { (result ≡ self_move dst src) × (T result → dst ≡ src) }
{
    match dst {
        Loc::Gpr { reg } => match src {
            Loc::Gpr { reg: other } => reg.n == other.n,
            _ => false,
        },
        Loc::Xmm { xmm } => match src {
            Loc::Xmm { xmm: other } => xmm.n == other.n,
            _ => false,
        },
        Loc::In { .. } | Loc::Out { .. } => false,
    }
}

/// Whether the instruction emits any code.
pub fn is_code<O>(inst: &Inst<O>) -> bool
    ensures { ¬ (T result) → Quiet inst.now }
{
    match *inst {
        Inst::Nop | Inst::Havoc { .. } => false,
        Inst::Move { dst, src } => !is_self_move(dst, src),
        Inst::Op { .. } | Inst::Call { .. } | Inst::Address { .. } => true,
    }
}

/// Whether the block has at most `max` instructions of code, and no call.
fn has_at_most<O, C>(f: &Func<O, C>, block: Label, max: u32) -> bool
    requires { Shaped f.now × (block.id < f.now.nblocks) }
    ensures { T result → max ≡ 0 → Silent f.now block.id }
{
    let insts = rows::block(f, block.id as usize).insts;
    let mut count = 0;
    for k in 0..insts.len {
        let inst = rows::inst(f, (insts.first + k) as usize);
        if let Inst::Call { .. } = *inst {
            return false;
        }
        if is_code(inst) {
            count += 1;
            if count > max {
                return false;
            }
        }
    }
    true
}

/// After allocation a block's depth is twice that of its loops, and one more unless it is rare.
pub fn loops(depth: u8) -> u8 {
    depth / 2
}

pub fn is_rare(depth: u8) -> bool {
    depth % 2 == 0
}

/// A rare block counts as one outside its loop. So heat 0 is rare and outside loops, and heat 1 is
/// outside loops or rare in one loop.
pub fn heat(depth: u8) -> u8
    ensures { result ≤ 128 }
{
    depth / 2 + depth % 2
}

/// Whether a jump to the block may become a copy of it. Outside loops, and for a rare block of one loop,
/// only its end is copied.
pub fn can_duplicate<O, C>(f: &Func<O, C>, block: Label) -> bool
    requires { Shaped f.now × (block.id < f.now.nblocks) }
{
    let most = match heat(rows::block(f, block.id as usize).depth) {
        0 | 1 => 0,
        _ => MAX_DUPLICATED,
    };
    has_at_most(f, block, most)
}

/// Where a jump to `to` ends up, past empty blocks.
pub fn jump_target<O, C>(f: &Func<O, C>, to: Label) -> Label
    requires { Shaped f.now × (to.id < f.now.nblocks) }
    ensures { Threads f.now to.id result.id × (result.id < f.now.nblocks) }
{
    let mut at = to;
    for counter in 0..MAX_THREADED {
        let term = &rows::block(f, at.id as usize).term;
        match *term {
            Term::Jmp { to } => {
                if !has_at_most(f, at, 0) {
                    return at;
                }
                at = to;
            }
            _ => return at,
        }
    }
    at
}

/// The threaded target of the terminator's nth edge.
pub fn edge<O, C>(f: &Func<O, C>, term: &Term<C>, nth: u32) -> Label
    requires { Shaped f.now × EndGoes f.now term.now × (nth < edge_count term.now) }
    ensures {
        Threads f.now (edge_at f.now term.now nth).id result.id × (result.id < f.now.nblocks)
    }
{
    jump_target(f, regs::edge(f, term, nth))
}
