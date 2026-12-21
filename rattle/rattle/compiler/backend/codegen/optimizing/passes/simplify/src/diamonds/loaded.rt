// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether a loop has just loaded a number.

use ids::{Label, Run};
use mid::{BLOCKS, Func, INSTS, Inst, Operand, Reg};
use mid_flow::graph::{EDGES, Graph};
use mid_flow::loops::Loops;

/// Where a value comes from, going back over lines that read one register.
#[derive(Clone, Copy)]
enum Source {
    Load,
    Reg { reg: Reg },
}

fn source_before(inst: &Inst, at: Reg) -> Source {
    match *inst {
        Inst::Load { dst, .. } if dst.id == at.id => Source::Load,
        Inst::Move {
            dst,
            src: Operand::Reg { reg },
        }
        | Inst::Bin {
            dst,
            lhs: Operand::Reg { reg },
            rhs: Operand::Imm { .. },
            ..
        }
        | Inst::Div {
            dst,
            lhs: Operand::Reg { reg },
            rhs: Operand::Imm { .. },
            ..
        }
        | Inst::Sext { dst, src: reg, .. }
        | Inst::Zext { dst, src: reg, .. }
        | Inst::AssumeFits { dst, src: reg, .. }
            if dst.id == at.id => { Source::Reg { reg } }
        _ => Source::Reg { reg: at },
    }
}

fn source_in(f: &Func, insts: Run, of: Reg) -> Source {
    let mut at = of;
    let mut k = insts.len;
    while k > 0 {
        k -= 1;
        let inst = &f.insts[(insts.first as usize + k as usize) % INSTS];
        let Source::Reg { reg } = source_before(inst, at) else {
            return Source::Load;
        };
        at = reg;
    }
    Source::Reg { reg: at }
}

/// How many blocks are searched for the load.
const MAX_BLOCKS: u32 = 4;

/// Whether a load gives the value, in `from` or on the one way to it, at the same depth of loops.
pub fn is_loaded(f: &Func, g: &Graph, loops: &Loops, from: Label, tested: Reg) -> bool {
    let depth = loops.depth[from.id as usize % BLOCKS];
    let mut at = tested;
    let mut b = from.id as usize % BLOCKS;
    for counter in 0..MAX_BLOCKS {
        if loops.depth[b % BLOCKS] != depth {
            return false;
        }
        let Source::Reg { reg } = source_in(f, f.blocks[b % BLOCKS].insts, at) else {
            return true;
        };
        let ways = g.preds[b % BLOCKS];
        if ways.len != 1 {
            return false;
        }
        at = reg;
        b = g.sources[ways.first as usize % EDGES].id as usize;
    }
    false
}
