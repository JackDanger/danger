// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Products by a number beside a power of two.

ghost { from Rattle.mid.types use BinOp, Operand };
ghost { from Rattle.simplify.specs.Walk.Reading use BesidePower };
ghost {
  from Rattle.simplify.specs.Walk.Told use Aimed, Holding, Live, Valued, WalkOk, out_of, word_of
};
ghost { from Rattle.walk_rules.specs.Lemmas.Arith use P };
ghost { from Rattle.walk_rules.specs.Lemmas.Arms.Kit use On };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::walk::arith::plain;
use crate::walk::state::{Dest, Walk};
use machine::Size;
use mid::{BinOp, Operand};
use mid_func::operand::imm;

/// Whether the factor is 1 more or 1 less than a power of two, from 15 up. Below 2 ^ 31 the power
/// is a shift within a word of either size.
pub fn is_beside(n: u64) -> bool
    ensures { T result → BesidePower n }
{
    if n < 15 || n >= 1 << 31 {
        return false;
    }
    if u64::count_ones(n + 1) == 1 {
        return true;
    }
    u64::count_ones(n - 1) == 1
}

/// A product by 1 more or 1 less than a power of two is a shift and a sum or a difference.
pub fn beside(w: &mut Walk, dest: Dest, s: Size, a: Operand, n: u64) -> Operand
    requires {
        WalkOk w.old × Aimed (out_of w.old) dest × Live (out_of w.old) a × (n < P s) × BesidePower n
    }
    ensures {
        Valued w.old w.new dest (Holding a) (word_of (On s BinOp.Mul a (Operand.Imm n))) result
    }
{
    if u64::count_ones(n + 1) == 1 {
        let by = u64::trailing_zeros(n + 1) as u64;
        let up = plain(w, Dest::Fresh, BinOp::Shl, s, a, imm(by));
        return plain(w, dest, BinOp::Sub, s, up, a);
    }
    let by = u64::trailing_zeros(n - 1) as u64;
    let up = plain(w, Dest::Fresh, BinOp::Shl, s, a, imm(by));
    plain(w, dest, BinOp::Add, s, up, a)
}
