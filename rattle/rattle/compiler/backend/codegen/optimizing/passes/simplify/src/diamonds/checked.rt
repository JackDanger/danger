// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A short arm that only a check keeps from being flattened, as `if x > y { sum += x }` has. Its
//! lines rise above the branch, and `either` then makes the check there too. Where the check
//! passes, as it mostly does, the walk drops the arm's own, and the branch can be flattened.

ghost { from Rattle.mid.specs.Grown use RowsGrew, Sized };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost { from Rattle.simplify.specs.Kept use Good };

use crate::analyses::Analyses;
use crate::blocks::row_in;
use crate::diamonds::loaded::is_loaded;
use crate::edit;
use crate::motion::hoist::may_run_early;
use crate::ssa::roles::Roles;
use crate::values::eval;
use ids::{Class, Label, Run};
use machine::Width;
use mid::{BLOCKS, BinOp, Cond, Func, Inst, Operand, REGS, Reg, Term, Test, UnOp};
use mid_func::build;
use mid_func::operand::{is_imm, reg, same};
use support::run::EMPTY;
use support::word;

/// The most lines in the arms, and the most values that they hand on.
const MAX_LINES: u32 = 6;

const MAX_HANDED: u32 = 2;

/// No block of an arm has more rows.
const MAX_ROWS: u32 = 16;

/// What one way from the branch does before it meets the other.
#[derive(Clone, Copy)]
struct Way {
    merge: Label,
    lines: u32,
    /// The block whose rows hand values on.
    last: Label,
    is_checked: bool,
}

fn rows_of(f: &Func, b: Label) -> Run {
    f.blocks[b.id as usize % BLOCKS].insts
}

fn hands_on(roles: &Roles, inst: Inst) -> bool {
    match inst {
        Inst::Move { dst, .. } => (dst.id as usize) < REGS && roles.is_phi(dst),
        _ => false,
    }
}

impl Way {
    /// With the rows of the block, if all may run early. What a check has shown may not be assumed
    /// before it.
    fn through(mut self, f: &Func, roles: &Roles, b: Label, is_checked: bool) -> Option<Way> {
        let insts = rows_of(f, b);
        if insts.len > MAX_ROWS {
            return None;
        }
        for k in 0..insts.len {
            let inst = row_in(f, insts, k);
            match inst {
                Inst::Nop => {}
                Inst::AssumeFits { .. } if is_checked => {}
                Inst::Move { .. } if hands_on(roles, inst) => {}
                Inst::Move { .. } => return None,
                _ if may_run_early(&inst) => self.lines = self.lines.saturating_add(1),
                _ => return None,
            }
        }
        self.last = b;
        Some(self)
    }
}

fn stops(f: &Func, b: Label) -> bool {
    matches!(f.blocks[b.id as usize % BLOCKS].term, Term::Stuck)
}

pub fn is_alone(a: &Analyses, b: Label) -> bool {
    a.graph.preds[b.id as usize % BLOCKS].len == 1
}

/// The check that ends the block, and where it goes on.
pub fn check_of(f: &Func, b: Label) -> Option<(Test, Label)> {
    let Term::Branch { test, yes, no } = f.blocks[b.id as usize % BLOCKS].term else {
        return None;
    };
    if stops(f, yes) {
        Some((test, no))
    } else if stops(f, no) {
        Some((test, yes))
    } else {
        None
    }
}

fn way_from(f: &Func, a: &Analyses, roles: &Roles, from: Label, first: Label) -> Option<Way> {
    let mut way = Way {
        merge: first,
        lines: 0,
        last: from,
        is_checked: false,
    };
    if !is_alone(a, first) {
        return Some(way);
    }
    if let Some((_, next)) = check_of(f, first) {
        way = way.through(f, roles, first, false)?;
        way.merge = next;
        way.is_checked = true;
        if !is_alone(a, next) {
            return Some(way);
        }
    }
    let Term::Jump { to } = f.blocks[way.merge.id as usize % BLOCKS].term else {
        return None;
    };
    way = way.through(f, roles, way.merge, true)?;
    way.merge = to;
    Some(way)
}

fn has_move(f: &Func, b: Label, to: Reg, from: Operand) -> bool {
    let insts = rows_of(f, b);
    for k in 0..insts.len {
        if let Inst::Move { dst, src } = row_in(f, insts, k) {
            if dst.id == to.id {
                return same(src, from);
            }
        }
    }
    false
}

/// How many integers block `b` hands on that `other` does not. `None` if there is a float.
fn differences(f: &Func, roles: &Roles, b: Label, other: Label) -> Option<u32> {
    let insts = rows_of(f, b);
    let mut count = 0u32;
    for k in 0..insts.len {
        let inst = row_in(f, insts, k);
        if let Inst::Move { dst, src } = inst {
            if hands_on(roles, inst) && !has_move(f, other, dst, src) {
                if f.classes[dst.id as usize % REGS] != Class::Int {
                    return None;
                }
                count = count.saturating_add(1);
            }
        }
    }
    Some(count)
}

/// Such a test is seldom predicted.
fn tests_data(f: &Func, a: &Analyses, b: Label, test: Test) -> bool {
    let Test::Int { lhs, rhs, .. } = test else {
        return false;
    };
    let is_data = |x: Operand| match x {
        Operand::Reg { reg } => is_loaded(f, &a.graph, &a.loops, b, reg),
        Operand::Imm { .. } => false,
    };
    is_data(lhs) || is_data(rhs)
}

/// The line of the block that writes the operand, or `Nop`.
fn writer(f: &Func, b: Label, a: Operand) -> Inst {
    let insts = rows_of(f, b);
    for k in 0..insts.len {
        let inst = row_in(f, insts, k);
        match inst {
            Inst::Un { dst, .. } | Inst::Set { dst, .. } | Inst::Bin { dst, .. } => {
                if same(reg(dst), a) {
                    return inst;
                }
            }
            _ => {}
        }
    }
    Inst::Nop
}

/// How many blocks up from the arm a line of its check is sought. The other arm's check may have
/// raised it.
const MAX_ABOVE: u32 = 3;

fn writer_above(f: &Func, a: &Analyses, arm: Label, of: Operand) -> Inst {
    let mut b = arm;
    for counter in 0..MAX_ABOVE {
        let found = writer(f, b, of);
        if !matches!(found, Inst::Nop) {
            return found;
        }
        b = a.dom.idom[b.id as usize % BLOCKS];
    }
    Inst::Nop
}

fn flips(inst: Inst, x: Operand) -> bool {
    match inst {
        Inst::Un { src, .. } => same(reg(src), x),
        _ => false,
    }
}

/// Whether the arm's check, or a line of two operands in the arm, reads the operand.
fn reads(f: &Func, arm: Label, check: Test, a: Operand) -> bool {
    let insts = rows_of(f, arm);
    let mut found = match check {
        Test::Int { lhs, rhs, .. } => same(lhs, a) || same(rhs, a),
        Test::Float { .. } => false,
    };
    for k in 0..insts.len {
        found |= match row_in(f, insts, k) {
            Inst::Bin { lhs, rhs, .. } => same(lhs, a) || same(rhs, a),
            Inst::Un { src, .. } => same(reg(src), a),
            _ => false,
        };
    }
    found && !is_imm(a)
}

/// Whether the values that skip the arm may be far from 0: a mark such as the greatest number, or
/// what lies above a limit. `holding` holds in the arm.
fn skips_large(holding: Cond, w: Width, rhs: Operand) -> bool {
    match (holding, rhs) {
        (Cond::Ne, Operand::Imm { bits }) => word::low(w, bits) >= word::mask(w) / 2,
        (Cond::Ult | Cond::Ule, _) => true,
        (Cond::Ugt | Cond::Uge, Operand::Reg { .. }) => true,
        _ => false,
    }
}

fn adds(inst: Inst, term: Operand) -> bool {
    match inst {
        Inst::Bin {
            op: BinOp::Add,
            lhs,
            rhs,
            ..
        } => same(lhs, term) || same(rhs, term),
        _ => false,
    }
}

/// Whether the check is of a sum, and passes as a rule where the arm is skipped too. A difference
/// with no sign mostly needs the branch's test, and so does a check that knows a sign from it.
pub fn passes_anyway(f: &Func, a: &Analyses, arm: Label, test: Test, holds: bool) -> bool {
    let (Some((check, _)), Test::Int { cond, w, lhs, rhs }) = (check_of(f, arm), test) else {
        return false;
    };
    let Test::Int {
        cond: asked,
        w: width,
        lhs: total,
        rhs: bound,
    } = check
    else {
        return false;
    };
    let made = writer_above(f, a, arm, bound);
    let shares = reads(f, arm, check, lhs)
        || reads(f, arm, check, rhs)
        || flips(made, lhs)
        || flips(made, rhs);
    let holding = if holds { cond } else { eval::negated(cond) };
    // A sum that is wider than what the branch tests has room for the greatest of those.
    if shares && word::bits(width) <= word::bits(w) && skips_large(holding, w, rhs) {
        return false;
    }
    match (asked, bound, made) {
        (Cond::Ugt, Operand::Imm { bits }, _) => word::low(width, bits) >= word::mask(width) / 2,
        (Cond::Ugt, _, Inst::Un { op: UnOp::Not, .. }) | (Cond::Ne, _, Inst::Set { .. }) => true,
        (Cond::Ult, _, _) => adds(writer(f, arm, total), bound),
        (Cond::Slt, _, _) => !shares || !eval::is_signed(cond),
        _ => false,
    }
}

/// The first arm of the branch in block `b` that ends in such a check.
pub fn arm_of(f: &Func, a: &Analyses, roles: &Roles, b: Label) -> Option<Label> {
    let Term::Branch { test, yes, no } = f.blocks[b.id as usize % BLOCKS].term else {
        return None;
    };
    if a.loops.depth[b.id as usize % BLOCKS] == 0 {
        return None;
    }
    let (x, y) = (
        way_from(f, a, roles, b, yes)?,
        way_from(f, a, roles, b, no)?,
    );
    let is_short = x.lines.saturating_add(y.lines) <= MAX_LINES;
    if x.merge.id != y.merge.id
        || !is_short
        || !(x.is_checked || y.is_checked)
        || !tests_data(f, a, b, test)
    {
        return None;
    }
    if (x.is_checked && !passes_anyway(f, a, yes, test, true))
        || (y.is_checked && !passes_anyway(f, a, no, test, false))
    {
        return None;
    }
    let handed = differences(f, roles, x.last, y.last)?.max(differences(f, roles, y.last, x.last)?);
    if handed > MAX_HANDED {
        return None;
    }
    // An arm that only stops or goes on is what this step leaves where the check fails.
    let (arm, way) = if x.is_checked { (yes, x) } else { (no, y) };
    if way.lines == 0 { None } else { Some(arm) }
}

/// The block after the arm's jump, if a tidying would make one block of them.
fn rest_of(f: &Func, a: &Analyses, arm: Label) -> Option<Label> {
    let Term::Jump { to } = f.blocks[arm.id as usize % BLOCKS].term else {
        return None;
    };
    if is_alone(a, arm) && is_alone(a, to) {
        Some(to)
    } else {
        None
    }
}

fn hides(f: &Func, a: &Analyses, arm: Label, other: Label) -> bool {
    match rest_of(f, a, arm) {
        Some(rest) => check_of(f, rest).is_some() || check_of(f, other).is_some(),
        None => false,
    }
}

/// Whether a tidying may show such an arm.
pub fn hides_one(f: &Func, a: &Analyses) -> bool
    requires { Good f.now }
{
    for b in 0..f.nblocks {
        let from = Label { id: b as u32 };
        let Term::Branch { test, yes, no } = f.blocks[b % BLOCKS].term else {
            continue;
        };
        let may = hides(f, a, yes, no) || hides(f, a, no, yes);
        if a.loops.depth[b % BLOCKS] > 0 && may && tests_data(f, a, from, test) {
            return true;
        }
    }
    false
}

/// Pushes the rows that hand a value on, or the others.
fn push_rows(out: &mut Func, roles: &Roles, insts: Run, handing: bool)
    requires { Sized out.old }
    ensures { Sized out.new × RowsGrew out.old out.new }
{
    for k in 0..insts.len {
        let inst = row_in(out, insts, k);
        if hands_on(roles, inst) == handing {
            build::push(out, inst);
        }
    }
}

/// Writes block `b` anew: the lines of the first two runs, then what the last hands on.
fn rewrite(out: &mut Func, roles: &Roles, b: Label, own: Run, raised: Run, last: Run)
    requires { Sized out.old × (b.id < BLOCKS) }
    ensures { Sized out.new }
{
    let term = out.blocks[b.id as usize].term;
    build::start(out, b);
    push_rows(out, roles, own, false);
    push_rows(out, roles, raised, false);
    push_rows(out, roles, last, true);
    build::end(out, b, term);
}

/// Writes `f` to `out` with the lines of such arms above their branches.
pub fn raise(f: &Func, out: &mut Func, a: &Analyses, roles: &Roles)
    requires { Good f.now × Sized out.old }
    ensures { Sized out.new }
{
    edit::copy(f, out);
    for b in 0..f.nblocks {
        let from = Label { id: b as u32 };
        let Some(arm) = arm_of(f, a, roles, from) else {
            continue;
        };
        if arm.id as usize >= BLOCKS {
            continue;
        }
        let (own, raised) = (rows_of(out, from), rows_of(out, arm));
        rewrite(out, roles, from, own, raised, own);
        rewrite(out, roles, arm, EMPTY, EMPTY, raised);
    }
}
