// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Unrolls counted loops. A loop of few turns becomes its turns in a row. Another gets a fast loop
//! in front of it, which takes several turns at a time while a test says that they all run; the old
//! loop takes the rest. Of a large loop the fast loop takes the usual way round alone. The copies
//! keep their tests, and the next value numbering decides them. Where several counters end a loop,
//! each further counter gets a guard of its own. A loop copied whole in a nest gets a second set of
//! copies, under guards that each side of an unknown length has as many items as the known ones.

mod budget;
pub mod chains;
pub mod copying;
mod count;
pub mod counted;
pub mod firsts;
mod frame;
pub mod inputs;
mod items;
pub mod latches;
pub mod limits;
pub mod measure;
mod moves;
pub mod peel;
mod periods;
mod running;
mod searches;
mod sides;
pub mod states;
mod triangles;
pub mod unswitch;
pub mod waiting;
mod ways;

ghost { from Rattle.mid.specs.Grown use RowsGrew, Sized };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS, REGS };
ghost { from Rattle.simplify.specs.Bounds.Copying use Grew };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.Bounds.Lent use Ready as Ready_, Stepped };
ghost { from Rattle.simplify.specs.Renaming use EndsIn };
ghost { from Rattle.simplify.specs.Bounds.Unrolling use Blocks, Fitting, NoCases };
ghost { from Rattle.simplify.specs.View use Analyzed };
ghost { from Rattle.simplify.specs.TheConstants use unroll-counted-PLANS as PLANS };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::branches::copies::{has_room, redirect};
use crate::ssa::roles::{Role, Roles};
use crate::steps::keep::{keep_if_hoisted, keep_if_reshaped, is_ssa_so_far};
use crate::steps::start_copy;
use crate::unroll::copying::{copy_rest, copy_up_to_phis};
use crate::{Scratch, edit};
use check_reshape::Origin;
use copying::{branch, copy_loops, set_end};
use counted::{Guard, PLANS, Part, Plan, Tables, Unrolling};
use ids::{Class, Label, Run};
use machine::Size;
use mid::{BLOCKS, BinOp, Func, Inst, REGS, Reg, Term};
use mid_func::build;
use mid_func::operand::{imm, reg};
use sides::{MAX_SIDES, Sides};
use support::word;

/// Returns whether it found a loop. The function is then no longer in SSA form.
pub fn unroll(f: &mut Func, spare: &mut Func, s: &mut Scratch, kind: Unrolling) -> bool
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new × Analyzed s.new.analyses f.new }
{
    if s.stopped {
        return false;
    }
    counted::search(f, &s.analyses, &s.roles, &mut s.unroll, kind);
    if s.unroll.nplans == 0 || f.nregs + PLANS > REGS {
        return false;
    }
    let limits = f.nregs;
    let fronts = f.nblocks;
    let is_fast = kind.is_fast();
    if is_fast {
        add_limits(f, spare, s);
    }
    if is_fast || s.unroll.guards_whole {
        add_gates(f, spare, s, fronts);
    }
    start_copy(f, spare, s);
    copy_loops(f, spare, &mut s.origins, &s.unroll, limits, fronts);
    keep_if_reshaped(f, spare, s);
    s.analyses.update(f);
    true
}

/// Adds the blocks before each head that the copies need, from the row `fronts` on.
fn add_gates(f: &mut Func, spare: &mut Func, s: &mut Scratch, fronts: usize)
    requires { Ready_ f.old spare.old s.old × (fronts ≤ BLOCKS) }
    ensures { Stepped f.old f.new spare.new s.new }
{
    start_copy(f, spare, s);
    add_fronts(f, spare, &mut s.origins, &s.unroll);
    add_steps(spare, &mut s.origins, &s.unroll, fronts);
    keep_if_reshaped(f, spare, s);
}

/// Gives each plan a register, which holds the limit of its guard if that is computed.
fn add_limits(f: &mut Func, spare: &mut Func, s: &mut Scratch)
    requires {
        Ready_ f.old spare.old s.old
        × Analyzed s.old.analyses f.old
        × (f.old.nregs + PLANS ≤ REGS)
        × (s.old.unroll.nplans ≤ PLANS)
    }
    ensures { Stepped f.old f.new spare.new s.new }
{
    let plans = s.unroll.nplans;
    for k in 0..plans {
        s.roles.of[f.nregs + k] = Role::Value;
    }
    if is_ssa_so_far(f, s) {
        edit::begin(f, spare);
        edit::name_blocks(f, spare);
        for counter in 0..plans {
            build::fresh(spare, Class::Int);
        }
        for b in 0..f.nblocks {
            copy_with_limits(f, spare, &s.roles, &s.unroll, Label { id: b as u32 });
        }
        keep_if_hoisted(f, spare, s);
    }
}

fn push_limits(out: &mut Func, t: &Tables, b: Label, limits: usize)
    requires { Sized out.old × (limits ≤ REGS) }
    ensures { Sized out.new × RowsGrew out.old out.new }
{
    for k in 0..t.nplans {
        if k >= PLANS {
            return;
        }
        let plan = &t.plans[k];
        if plan.entry.id != b.id {
            continue;
        }
        let (base, by) = match plan.guard {
            Guard::Below { base, less, .. } => (base, word::neg(less)),
            Guard::Above { base, more, .. } => (base, more),
            Guard::None | Guard::Fixed { .. } => continue,
        };
        let limit = Inst::Bin {
            op: BinOp::Add,
            s: Size::S64,
            dst: Reg {
                id: (limits + k) as u32,
            },
            lhs: reg(base),
            rhs: imm(by),
        };
        build::push(out, limit);
    }
}

fn copy_with_limits(f: &Func, out: &mut Func, roles: &Roles, t: &Tables, b: Label)
    requires { Good f.now × Sized out.old × (b.id < f.now.nblocks) }
    ensures { Sized out.new }
{
    let rest = copy_up_to_phis(f, out, roles, b);
    push_limits(out, t, b, f.nregs);
    copy_rest(f, out, b, rest);
}

pub fn empty_block(out: &mut Func, origins: &mut [Origin], origin: Origin, term: Term) -> Label
    requires { Sized out.old × EndsIn out.old × (length origins.old ≡ BLOCKS) × NoCases term }
    ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) × (result.id < BLOCKS) }
{
    let new = build::label(out);
    origins[new.id as usize] = origin;
    build::start(out, new);
    build::end(out, new, term);
    new
}

/// Whether the plan names blocks of the function, and its copies are within the limit.
fn fits(f: &Func, t: &Tables, plan: &Plan) -> bool
    ensures { T result → Fitting f.now t.now plan.now }
{
    if plan.entry.id as usize >= f.nblocks {
        return false;
    }
    if plan.copies > counted::MAX_COPIES {
        return false;
    }
    counted::are_blocks(f, t, plan.blocks)
}

/// Redirects the edges of the listed blocks.
fn redirect_all(f: &Func, out: &mut Func, t: &Tables, blocks: Run, old: Label, new: Label)
    requires {
        Sized out.old
        × EndsIn out.old
        × (f.now.nblocks ≤ out.old.nblocks)
        × Blocks f.now t.now blocks
    }
    ensures { Grew out.old out.new }
{
    for n in 0..blocks.len {
        redirect(out, t.members[(blocks.first + n) as usize], old, new);
    }
}

fn redirect_every(f: &Func, out: &mut Func, old: Label, new: Label)
    requires { Sized out.old × EndsIn out.old × (f.now.nblocks ≤ out.old.nblocks) }
    ensures { Grew out.old out.new }
{
    for b in 0..f.nblocks {
        redirect(out, Label { id: b as u32 }, old, new);
    }
}

/// Puts an empty block in front of each head, which a guard copies, and before it a gate, which
/// will hold a test. The way in passes the gate. A whole loop comes round to the front, and a loop
/// of which one way is copied comes round to the gate, so that it has one entry.
fn add_fronts(f: &Func, out: &mut Func, origins: &mut [Origin], t: &Tables)
    requires {
        Good f.now
        × Sized out.old
        × EndsIn out.old
        × (f.now.nblocks ≤ out.old.nblocks)
        × (length origins.old ≡ BLOCKS)
    }
    ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) }
{
    let mut k = 0;
    while k < t.nplans && k < PLANS && has_room(out) {
        let plan = &t.plans[k];
        k += 1;
        if !fits(f, t, plan) {
            return;
        }
        let head = t.members[plan.blocks.first as usize];
        let front = empty_block(out, origins, Origin::Inserted, Term::Jump { to: head });
        let gate = empty_block(out, origins, Origin::Inserted, Term::Jump { to: front });
        if plan.part == Part::Whole {
            redirect(out, plan.entry, head, gate);
            redirect_all(f, out, t, plan.blocks, head, front);
        } else {
            redirect_every(f, out, head, gate);
        }
    }
}

/// Puts an empty block between the front and the head for each further guard to copy.
fn add_steps(out: &mut Func, origins: &mut [Origin], t: &Tables, fronts: usize)
    requires { Sized out.old × EndsIn out.old × (length origins.old ≡ BLOCKS) × (fronts ≤ BLOCKS) }
    ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) }
{
    let end = out.nblocks;
    let mut k = 0;
    while k < t.nplans && k < PLANS && has_room(out) && fronts + 2 * k < end {
        let front = Label {
            id: (fronts + 2 * k) as u32,
        };
        for counter in 0..t.plans[k].sides.len.min(MAX_SIDES) {
            if let Term::Jump { to } = out.blocks[front.id as usize].term {
                let step = empty_block(out, origins, Origin::Inserted, Term::Jump { to });
                set_end(out, front, Term::Jump { to: step });
            }
        }
        k += 1;
    }
}

/// The nth block after `from` by jumps.
fn jumped_to(f: &Func, from: Label, nth: usize) -> Label {
    let mut at = from;
    for counter in 0..nth {
        if let Term::Jump { to } = f.blocks[at.id as usize % BLOCKS].term {
            at = to;
        }
    }
    at
}

/// Writes the further guards, which lead to `copies` or else to `rest`. Returns the first.
fn guard_sides(
    f: &Func,
    out: &mut Func,
    origins: &mut [Origin],
    sides: &Sides,
    front: Label,
    copies: Label,
    rest: Label,
) -> Label
    requires { Sized out.old × EndsIn out.old × (length origins.old ≡ BLOCKS) }
    ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) }
{
    let mut next = copies;
    let mut k = sides.len.min(MAX_SIDES);
    while k > 0 {
        k -= 1;
        if let Guard::Fixed { test } = sides.guards[k] {
            let block = jumped_to(f, front, k + 1);
            next = empty_block(
                out,
                origins,
                Origin::From { block },
                branch(test, next, rest),
            );
        }
    }
    next
}
