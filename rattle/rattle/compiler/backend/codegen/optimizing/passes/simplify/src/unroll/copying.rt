// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The copies of a loop's blocks, and the edges that lead to them.

ghost { from Rattle.mid.specs.Grown use IsOpen, Sized };
ghost { from Rattle.mid.specs.Shape use Within as Within_ };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS, REGS };
ghost { from Rattle.simplify.specs.Bounds.Copying use Grew };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.Renaming use EndsIn };
ghost { from Rattle.simplify.specs.Bounds.Unrolling use Blocks, Fitting, NoCases };
ghost { from Rattle.simplify.specs.Variants use a_term_branch };

use crate::branches::copies::{has_room, redirect};
use crate::edit;
use crate::motion::hoist::writes_phi;
use crate::ssa::roles::Roles;
use crate::unroll::counted::{Guard, PLANS, Part, Plan, Tables};
use crate::unroll::{empty_block, fits, guard_sides, redirect_all};
use check_reshape::Origin;
use ids::{Label, Run};
use machine::Width;
use mid::{BLOCKS, Cond, Func, Operand, REGS, Reg, Term, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};

/// Starts the block with the rows before the writes of phi registers, which end it. Returns those.
pub fn copy_up_to_phis(f: &Func, out: &mut Func, roles: &Roles, b: Label) -> Run
    requires { Good f.now × Sized out.old × (b.id < f.now.nblocks) }
    ensures { Sized out.new × IsOpen out.new b.id × Within_ result f.now.ninsts }
{
    build::start(out, b);
    let insts = f.blocks[b.id as usize].insts;
    let mut len = 0;
    while len < insts.len && !writes_phi(roles, &f.insts[(insts.first + len) as usize]) {
        len += 1;
    }
    let first = insts.first;
    edit::copy_insts(f, out, Run { first, len });
    Run {
        first: first + len,
        len: insts.len - len,
    }
}

pub fn copy_rest(f: &Func, out: &mut Func, b: Label, rest: Run)
    requires {
        Good f.now
        × Sized out.old
        × (b.id < f.now.nblocks)
        × IsOpen out.old b.id
        × Within_ rest f.now.ninsts
    }
    ensures { Sized out.new }
{
    edit::copy_insts(f, out, rest);
    let term = edit::copy_term(f, out, f.blocks[b.id as usize].term);
    build::end(out, b, term);
}

pub fn copy_block(f: &Func, out: &mut Func, origins: &mut [Origin], block: Label)
    requires {
        Good f.now
        × Sized out.old
        × EndsIn out.old
        × (length origins.old ≡ BLOCKS)
        × (block.id < f.now.nblocks)
    }
    ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) }
{
    let new = build::label(out);
    origins[new.id as usize] = Origin::From { block };
    build::start(out, new);
    edit::copy_insts(f, out, f.blocks[block.id as usize].insts);
    let term = edit::copy_term(f, out, f.blocks[block.id as usize].term);
    build::end(out, new, term);
}

/// Copies the blocks once. The edges to `back` go to `next`. Returns the copy of the head.
fn copy_body(
    f: &Func,
    out: &mut Func,
    origins: &mut [Origin],
    t: &Tables,
    blocks: Run,
    back: Label,
    next: Label,
) -> Label
    requires {
        Good f.now
        × Sized out.old
        × EndsIn out.old
        × (length origins.old ≡ BLOCKS)
        × Blocks f.now t.now blocks
    }
    ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) }
{
    let first = out.nblocks as u32;
    for n in 0..blocks.len {
        copy_block(f, out, origins, t.members[(blocks.first + n) as usize]);
    }
    for new in first..out.nblocks as u32 {
        redirect(out, Label { id: new }, back, next);
        for n in 1..blocks.len {
            let old = t.members[(blocks.first + n) as usize];
            redirect(out, Label { id: new }, old, Label { id: first + n });
        }
    }
    Label { id: first }
}

/// Makes the plan's copies, the last turn first. Returns the start of the first.
fn copy_bodies(
    f: &Func,
    out: &mut Func,
    origins: &mut [Origin],
    t: &Tables,
    plan: &Plan,
    back: Label,
    last: Label,
) -> Label
    requires {
        Good f.now
        × Sized out.old
        × EndsIn out.old
        × (length origins.old ≡ BLOCKS)
        × Blocks f.now t.now plan.now.blocks
        × (plan.now.copies ≤ 64)
    }
    ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) }
{
    let mut next = last;
    for counter in 0..plan.copies {
        next = copy_body(f, out, origins, t, plan.blocks, back, next);
    }
    next
}

/// A bound below this cannot wrap within the few steps of the copies, so the next walk decides
/// their tests.
const BASE_LIMIT: u64 = 0x7fff_ffff;

pub fn branch(test: Test, yes: Label, no: Label) -> Term
    ensures { result ≡ a_term_branch test yes no }
{
    Term::Branch { test, yes, no }
}

pub fn below(lhs: Reg, rhs: Operand) -> Test {
    Test::Int {
        cond: Cond::Ult,
        w: Width::W64,
        lhs: reg(lhs),
        rhs,
    }
}

/// Replaces the end of a block.
pub fn set_end(out: &mut Func, block: Label, term: Term)
    requires { Sized out.old × EndsIn out.old × (block.id < BLOCKS) × NoCases term }
    ensures { Grew out.old out.new }
{
    out.blocks[block.id as usize].term = term;
}

/// The blocks of a fast loop. `gate` is on the way in, and goes to `fast` or else to `short`. From
/// `fast`, `guard` runs the copies, which start at `copies`, or else leaves by `rest`.
#[derive(Clone, Copy)]
pub struct FastLoop {
    gate: Label,
    fast: Label,
    pub guard: Label,
    pub copies: Label,
    rest: Label,
    short: Label,
}

/// Gives the guard and the gate the plan's tests.
fn set_tests(out: &mut Func, plan: &Plan, limit: Reg, l: FastLoop)
    requires {
        Sized out.old
        × EndsIn out.old
        × (plan.now.entry.id < BLOCKS)
        × (l.gate.id < BLOCKS)
        × (l.guard.id < BLOCKS)
    }
    ensures { Grew out.old out.new }
{
    match plan.guard {
        Guard::None => {}
        Guard::Fixed { test } => {
            set_end(out, l.guard, branch(test, l.copies, l.rest));
            set_end(out, l.gate, Term::Jump { to: l.fast });
        }
        Guard::Below {
            counter,
            base,
            least,
            ..
        } => {
            set_end(
                out,
                l.guard,
                branch(below(counter, reg(limit)), l.copies, l.rest),
            );
            set_end(
                out,
                l.gate,
                branch(below(base, imm(least)), l.short, l.fast),
            );
        }
        Guard::Above {
            counter,
            base,
            least,
            ..
        } => {
            set_end(
                out,
                l.guard,
                branch(below(limit, reg(counter)), l.copies, l.rest),
            );
            set_end(
                out,
                l.gate,
                branch(below(counter, imm(least)), l.rest, l.fast),
            );
            let is_small = below(base, imm(BASE_LIMIT));
            set_end(out, plan.entry, branch(is_small, l.gate, l.rest));
        }
    }
}

/// Builds the fast loop. `guard` runs the copies, which return to it, or else leaves by `rest` for
/// the old loop. `front` is the empty block in front of the head, and `limit` the plan's register.
fn copy_guarded(
    f: &Func,
    out: &mut Func,
    origins: &mut [Origin],
    t: &Tables,
    plan: &Plan,
    front: Label,
    limit: Reg,
)
    requires {
        Good f.now
        × Sized out.old
        × EndsIn out.old
        × (f.now.nblocks ≤ out.old.nblocks)
        × (length origins.old ≡ BLOCKS)
        × Fitting f.now t.now plan.now
        × (front.id + 1 < BLOCKS)
    }
    ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) }
{
    let jump = Term::Jump { to: front };
    let gate = Label { id: front.id + 1 };
    let head = t.members[plan.blocks.first as usize];
    let rest = empty_block(out, origins, Origin::Inserted, Term::Jump { to: head });
    let guard = empty_block(out, origins, Origin::From { block: front }, jump);
    let fast = empty_block(out, origins, Origin::Inserted, Term::Jump { to: guard });
    let is_whole = plan.part == Part::Whole;
    let back = if is_whole { front } else { gate };
    let bodies = copy_bodies(f, out, origins, t, plan, back, guard);
    let copies = guard_sides(f, out, origins, &plan.sides, front, bodies, rest);
    if plan.part == Part::LoneWay {
        redirect_all(f, out, t, plan.blocks, gate, head);
    }
    let short = if is_whole { rest } else { front };
    let l = FastLoop {
        gate,
        fast,
        guard,
        copies,
        rest,
        short,
    };
    set_tests(out, plan, limit, l);
}

/// Copies every turn of a loop that has a front, and again under the guards if it has any.
fn copy_whole(
    f: &Func,
    out: &mut Func,
    origins: &mut [Origin],
    t: &Tables,
    plan: &Plan,
    front: Label,
)
    requires {
        Good f.now
        × Sized out.old
        × EndsIn out.old
        × (length origins.old ≡ BLOCKS)
        × Fitting f.now t.now plan.now
        × (front.id + 1 < BLOCKS)
    }
    ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) }
{
    let mut start = copy_bodies(f, out, origins, t, plan, front, front);
    if plan.sides.len > 0 {
        let guarded = copy_bodies(f, out, origins, t, plan, front, front);
        start = guard_sides(f, out, origins, &plan.sides, front, guarded, start);
    }
    let gate = Label { id: front.id + 1 };
    set_end(out, gate, Term::Jump { to: start });
}

fn copy_loop(
    f: &Func,
    out: &mut Func,
    origins: &mut [Origin],
    t: &Tables,
    plan: &Plan,
    front: Label,
    limit: Reg,
)
    requires {
        Good f.now
        × Sized out.old
        × EndsIn out.old
        × (f.now.nblocks ≤ out.old.nblocks)
        × (length origins.old ≡ BLOCKS)
        × Fitting f.now t.now plan.now
        × (front.id + 1 < BLOCKS)
    }
    ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) }
{
    if let Guard::None = plan.guard {
        if t.guards_whole {
            return copy_whole(f, out, origins, t, plan, front);
        }
        let head = t.members[plan.blocks.first as usize];
        let start = copy_bodies(f, out, origins, t, plan, head, head);
        redirect(out, plan.entry, head, start);
        return;
    }
    copy_guarded(f, out, origins, t, plan, front, limit);
}

pub fn copy_loops(
    f: &Func,
    out: &mut Func,
    origins: &mut [Origin],
    t: &Tables,
    limits: usize,
    fronts: usize,
)
    requires {
        Good f.now
        × Sized out.old
        × EndsIn out.old
        × (f.now.nblocks ≤ out.old.nblocks)
        × (length origins.old ≡ BLOCKS)
        × (limits ≤ REGS)
        × (fronts ≤ BLOCKS)
    }
    ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) }
{
    let mut k = 0;
    while k < t.nplans && k < PLANS && has_room(out) {
        let plan = &t.plans[k];
        if !fits(f, t, plan) || fronts + 2 * k + 1 >= BLOCKS {
            return;
        }
        let front = Label {
            id: (fronts + 2 * k) as u32,
        };
        let limit = Reg {
            id: (limits + k) as u32,
        };
        copy_loop(f, out, origins, t, plan, front, limit);
        k += 1;
    }
}
