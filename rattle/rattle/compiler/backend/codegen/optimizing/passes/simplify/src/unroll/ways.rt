// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The usual way round a loop of many blocks, such as the way that plain text takes through a loop
//! over characters. A fast loop copies that way alone, and its other arms go on in the old loop.

ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.Bounds.Unrolling use Way };
ghost { from Rattle.simplify.specs.TheConstants use unroll-counted-MEMBERS as MEMBERS };

use crate::analyses::Analyses;
use crate::unroll::counted::Tables;
use crate::unroll::measure::{capped, def, measure_block};
use ids::{Label, Run};
use mid::{BLOCKS, Cond, Func, Inst, Operand, Term, Test};
use mid_func::operand::{imm, is_imm, reg, same};
use support::run;

/// The most blocks on a way, and what it may cost.
const MAX_LEN: usize = 4;

const MAX_COST: u32 = 12;

/// The first byte that is not ASCII.
const ASCII_LIMIT: u64 = 0x80;

/// Whether `part` is the low bits of `whole`.
fn is_cut(f: &Func, t: &Tables, part: Operand, whole: Operand) -> bool
    requires { Good f.now }
{
    let Operand::Reg { reg: part } = part else {
        return false;
    };
    match def(f, t, part) {
        Inst::Zext { src, .. } | Inst::Sext { src, .. } => same(reg(src), whole),
        _ => false,
    }
}

/// The outcome that the test usually has, if that is known: a byte is ASCII, and two values differ,
/// unless the test is whether a value fits fewer bits.
fn usual_outcome(f: &Func, t: &Tables, test: Test) -> Option<bool>
    requires { Good f.now }
{
    let Test::Int { cond, lhs, rhs, .. } = test else {
        return None;
    };
    let fits = is_cut(f, t, lhs, rhs) || is_cut(f, t, rhs, lhs);
    match cond {
        Cond::Ult if same(rhs, imm(ASCII_LIMIT)) => Some(true),
        Cond::Uge if same(rhs, imm(ASCII_LIMIT)) => Some(false),
        Cond::Ne if !is_imm(rhs) => Some(!fits),
        Cond::Eq if !is_imm(rhs) => Some(fits),
        _ => None,
    }
}

/// Whether the test may often end the loop: it is of floats, or of a flag, which may stand for
/// several tests.
fn is_flag(test: Test) -> bool {
    match test {
        Test::Int { rhs, .. } => same(rhs, imm(0)),
        Test::Float { .. } => true,
    }
}

/// Where the way goes from the end of a block of the loop at `head`.
fn onward(f: &Func, a: &Analyses, t: &Tables, head: Label, term: &Term) -> Option<Label>
    requires { Good f.now }
{
    match *term {
        Term::Jump { to } => Some(to),
        Term::Branch { test, yes, no } => {
            if yes.id >= BLOCKS as u32 || no.id >= BLOCKS as u32 {
                return None;
            }
            let mut takes_yes = a.loops.is_in(head, yes);
            if takes_yes && a.loops.is_in(head, no) {
                takes_yes = usual_outcome(f, t, test)?;
            } else if is_flag(test) {
                return None;
            }
            Some(if takes_yes { yes } else { no })
        }
        Term::Switch { .. } | Term::Return { .. } | Term::Stuck => None,
    }
}

/// Lists the way from row `first` of the members on, if it is short.
pub fn usual(f: &Func, a: &Analyses, t: &mut Tables, head: Label, first: usize) -> Option<Run>
    requires { Good f.now × (first + 4 ≤ MEMBERS) }
    ensures { Way first result × (t.new.nmembers ≡ t.old.nmembers) × (t.new.nplans ≡ t.old.nplans) }
{
    let mut at = head;
    let mut cost = 0;
    for row in first..first + MAX_LEN {
        if at.id as usize >= f.nblocks || !a.loops.is_in(head, at) {
            return None;
        }
        t.members[row] = at;
        cost = capped(cost, measure_block(f, a, head, at).cost);
        at = onward(f, a, t, head, &f.blocks[at.id as usize].term)?;
        if at.id == head.id {
            if cost > MAX_COST {
                return None;
            }
            return Some(run::from(first, row + 1));
        }
    }
    None
}
