// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Follows a counter back through lines.

ghost { from Rattle.counted_theory.specs.Sums use IsNot };
ghost { from Rattle.ids.specs.Rows use rows };
ghost { from Rattle.loops.specs.Counting use Followed };
ghost { from Rattle.mid.specs.Graph use line_of };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.Shape use InstRuns, Shaped, line_writes };
ghost { from Rattle.mid_func.specs.Filled use Room };
ghost { from Rattle.simplify_theory.specs.Uses use All };
ghost { from std.List use map };

use ids::Run;
use machine::Width;
use mid::{BinOp, Func, Inst, Operand};
use mid_func::operand::{reg, same};
use mid_func::regs;
use mid_func::regs::Regs;
use support::word;

/// What `base` held at an earlier point, and `by` more.
#[derive(Clone, Copy)]
pub struct Sum {
    pub base: Operand,
    pub by: u64,
}

/// Whether the row writes the operand.
fn writes(f: &Func, inst: &Inst, a: Operand, list: &mut Regs) -> bool
    requires { Room list.old × Sized f.now × InstRuns f.now inst.now }
    ensures {
        Room list.new × (result ≡ false → All (IsNot a) (line_writes (line_of f.now inst.now)))
    }
{
    regs::writes(f, inst, list);
    for k in 0..list.len {
        if same(a, reg(list.regs[k])) {
            return true;
        }
    }
    false
}

/// The sum before the row, in its low `w` bits, from the sum after it.
fn back_over(f: &Func, w: Width, inst: &Inst, after: Sum, list: &mut Regs) -> Option<Sum>
    requires { Room list.old × Sized f.now × InstRuns f.now inst.now }
    ensures { Room list.new × Followed w (line_of f.now inst.now ∷ []) after result }
{
    let by = after.by;
    match *inst {
        Inst::Move { dst, src } if same(after.base, reg(dst)) => {
            return Some(Sum { base: src, by });
        }
        Inst::AssumeFits { dst, src, .. } if same(after.base, reg(dst)) => {
            return Some(Sum { base: reg(src), by });
        }
        Inst::Bin {
            op: BinOp::Add,
            s,
            dst,
            lhs,
            rhs: Operand::Imm { bits },
        } if same(after.base, reg(dst)) && word::bits(w) <= word::bits(word::width_of(s)) => {
            let by = word::add(by, bits);
            return Some(Sum { base: lhs, by });
        }
        _ => {}
    }
    if writes(f, inst, after.base, list) {
        None
    } else {
        Some(after)
    }
}

pub fn back_over_rows(f: &Func, w: Width, insts: Run, after: Sum, list: &mut Regs) -> Option<Sum>
    requires {
        Room list.old × Sized f.now × Shaped f.now × (insts.first + insts.len ≤ f.now.ninsts)
    }
    ensures {
        Room list.new × Followed w (map (line_of f.now) (rows f.now.insts insts)) after result
    }
{
    let mut sum = after;
    let mut row = insts.first + insts.len;
    while row > insts.first {
        row -= 1;
        sum = back_over(f, w, &f.insts[row as usize], sum, list)?;
    }
    Some(sum)
}
