// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The calls and returns before which the upper halves of the vector registers hold nothing, so
//! that no `vzeroupper` is needed. A wrong answer costs time alone.

ghost { from Rattle.x64_layout.specs.View use CallsFit, Shaped };

use crate::steps;
use ids::Signatures;
use low_func::regs;
use wide_low::{BLOCKS, INSTS, Loc};
use wide_x64_low::{Func, Inst};
use x64::Op;

#[derive(Drop)]
pub struct Uppers {
    /// Whether some way into the block may leave them in use.
    pub used: [bool; BLOCKS],
    /// For a row that is a call, whether the upper halves hold nothing before it, so that it needs no
    /// `vzeroupper`.
    pub clean: [bool; INSTS],
    /// The same, of a block's end.
    pub ends_clean: [bool; BLOCKS],
}

/// A move of a vector register takes its whole span.
fn uses(inst: Inst) -> bool {
    match inst {
        Inst::Op {
            op: Op::Long { .. },
        } => true,
        Inst::Move {
            dst: Loc::Xmm { .. },
            ..
        } => true,
        _ => false,
    }
}

impl Uppers {
    /// Returns whether a successor's `used` changed.
    fn walk(&mut self, f: &Func, sigs: &Signatures, b: usize) -> bool
        requires { Shaped f.now × (b < f.now.nblocks) × CallsFit sigs.now f.now }
    {
        let block = f.blocks[b];
        let mut used = self.used[b];
        for row in block.insts.first..block.insts.first + block.insts.len {
            let inst = f.insts[row as usize];
            if let Inst::Call { callee } = inst {
                self.clean[row as usize] = !used;
                let sig = sigs.of[callee.id as usize];
                used = used && (sig.in_line || steps::suits(sigs, sig));
            }
            used = used || uses(inst);
        }
        self.ends_clean[b] = !used;
        let mut changed = false;
        for k in 0..regs::edges(&block.term) {
            let to = regs::edge(f, &block.term, k).id as usize % BLOCKS;
            if used && !self.used[to] {
                self.used[to] = true;
                changed = true;
            }
        }
        changed
    }

    /// `span` is how many bytes of a vector register the function uses. At 16 nothing has a
    /// `vzeroupper`, so the answers may stay as the last function left them.
    pub fn find(&mut self, f: &Func, sigs: &Signatures, span: u32)
        requires { Shaped f.now × CallsFit sigs.now f.now }
    {
        if span <= 16 {
            return;
        }
        for b in 0..f.nblocks {
            self.used[b] = false;
        }
        // Each round but the last marks a block.
        for counter in 0..f.nblocks + 1 {
            let mut changed = false;
            for b in 0..f.nblocks {
                changed |= self.walk(f, sigs, b);
            }
            if !changed {
                return;
            }
        }
        for row in 0..f.ninsts {
            self.clean[row] = false;
        }
        for b in 0..f.nblocks {
            self.ends_clean[b] = false;
        }
    }
}
