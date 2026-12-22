// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes the rooms, then empty blocks for the tests, and then the copies and the tests.

ghost { from Rattle.mid.specs.Grown use RowsGrew, Sized };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost { from Rattle.simplify.specs.Bounds.Copying use Grew };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.Renaming use EndsIn };
ghost { from Rattle.simplify.specs.TheConstants use unroll-limits-WANTS as WANTS };
ghost { from Rattle.simplify.specs.Bounds.Unrolling use Turns };
ghost { from Rattle.simplify.specs.View use Analyzed };

use crate::analyses::Analyses;
use crate::blocks::{in_order, way_to};
use crate::branches::copies::{has_room, redirect};
use crate::edit;
use crate::ssa::roles::Roles;
use crate::unroll::copying::{branch, copy_rest, copy_up_to_phis, set_end};
use crate::unroll::limits::{PLANS, Plan, Plans, ROOMS, Room, STEPS, WANTS, Want, int};
use crate::unroll::peel::{Loop, Twins};
use crate::unroll::unswitch::close;
use check_reshape::Origin;
use ids::{Class, Label};
use machine::Size;
use mid::{BLOCKS, BinOp, Cond, Func, Inst, Operand, Reg, Test, UnOp};
use mid_func::build;
use mid_func::operand::{imm, reg};

/// A lower limit leaves too few turns to earn back the tests.
const FEW_TURNS: u64 = 4;

impl Plan {
    /// The register that holds the room of a want.
    fn holder(&self, nth: usize, room: Room) -> Reg {
        match room {
            Room::Value { of } => of,
            _ => Reg {
                id: self.rooms.wrapping_add((nth % WANTS) as u32),
            },
        }
    }

    fn step(&self, nth: usize) -> Label {
        Label {
            id: self.steps.wrapping_add((nth % STEPS) as u32),
        }
    }

    fn push_rooms(&self, out: &mut Func)
        requires { Sized out.old }
        ensures { Sized out.new × RowsGrew out.old out.new }
    {
        let s = Size::S64;
        for k in 0..WANTS {
            if let Want::Within { room, .. } = self.wants[k] {
                let dst = self.holder(k, room);
                match room {
                    Room::Value { .. } => {}
                    Room::Rest { end, base } => {
                        let (op, lhs, rhs) = (BinOp::Sub, reg(end), reg(base));
                        build::push(
                            out,
                            Inst::Bin {
                                op,
                                s,
                                dst,
                                lhs,
                                rhs,
                            },
                        );
                    }
                    Room::Flipped { base } => {
                        let (op, src) = (UnOp::Not, base);
                        build::push(out, Inst::Un { op, s, dst, src });
                    }
                }
            }
        }
    }
}

fn push_rooms(out: &mut Func, plans: &Plans, b: Label)
    requires { Sized out.old }
    ensures { Sized out.new × RowsGrew out.old out.new }
{
    for k in 0..PLANS {
        if let Some(plan) = &plans.all[k] {
            if plan.entry.id == b.id {
                plan.push_rooms(out);
            }
        }
    }
}

fn copy_with_rooms(f: &Func, out: &mut Func, roles: &Roles, plans: &Plans, b: Label)
    requires { Good f.now × Sized out.old × (b.id < f.now.nblocks) }
    ensures { Sized out.new }
{
    let rest = copy_up_to_phis(f, out, roles, b);
    push_rooms(out, plans, b);
    copy_rest(f, out, b, rest);
}

/// Writes to `out` the function with the rooms computed before their loops.
pub fn add_rooms(f: &Func, out: &mut Func, roles: &Roles, plans: &Plans)
    requires { Good f.now × Sized out.old }
    ensures { Sized out.new }
{
    edit::begin(f, out);
    edit::name_blocks(f, out);
    for counter in 0..ROOMS {
        build::fresh(out, Class::Int);
    }
    for b in 0..f.nblocks {
        copy_with_rooms(f, out, roles, plans, Label { id: b as u32 });
    }
}

fn turn(out: &mut Func, from: Label, old: Label, new: Label)
    requires { Sized out.old × EndsIn out.old }
    ensures { Grew out.old out.new }
{
    if (from.id as usize) < out.nblocks {
        redirect(out, from, old, new);
    }
}

/// Turns the edges into the loop's head from `old` to `new`.
fn turn_all(turns: &Loop, out: &mut Func, old: Label, new: Label)
    requires { Turns turns.now × Sized out.old × EndsIn out.old }
    ensures { Grew out.old out.new }
{
    let g = &turns.analyses.graph;
    for k in 0..g.npreds(turns.head) {
        turn(out, g.pred(turns.head, k), old, new);
    }
}

fn add_steps_of(turns: &Loop, out: &mut Func, origins: &mut [Origin], plan: &Plan)
    requires { Turns turns.now × Sized out.old × EndsIn out.old × (length origins.old ≡ BLOCKS) }
    ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) }
{
    for nth in 1..STEPS {
        way_to(out, origins, plan.step(nth));
    }
    let front = way_to(out, origins, plan.head);
    turn_all(turns, out, plan.head, front);
    turn(out, plan.entry, front, plan.step(0));
}

/// Adds the empty blocks to `out`, a copy of `f`.
pub fn add_steps<'a>(
    f: &'a Func,
    out: &mut Func,
    origins: &mut [Origin],
    analyses: &'a Analyses,
    plans: &Plans,
)
    requires {
        Good f.now
        × Analyzed analyses.now f.now
        × Sized out.old
        × EndsIn out.old
        × (length origins.old ≡ BLOCKS)
    }
    ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) }
{
    for k in 0..PLANS {
        if let Some(plan) = &plans.all[k] {
            let head = plan.head;
            if in_order(&analyses.graph, head) {
                add_steps_of(&Loop { f, analyses, head }, out, origins, plan);
            }
        }
    }
}

/// Where a test leads if it has the outcome that the copy wants, and if not.
#[derive(Clone, Copy)]
struct Ways {
    on: Label,
    old: Label,
}

fn ask(out: &mut Func, origins: &mut [Origin], at: Label, test: Test, holds: bool, ways: Ways)
    requires { Sized out.old × EndsIn out.old × (length origins.old ≡ BLOCKS) }
    ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) }
{
    let pass = way_to(out, origins, ways.on);
    let fail = way_to(out, origins, ways.old);
    let (yes, no) = if holds { (pass, fail) } else { (fail, pass) };
    if (at.id as usize) < out.nblocks {
        set_end(out, at, branch(test, yes, no));
    }
}

/// The tests of a want, in its two blocks. `after` says where they lead.
fn ask_want(out: &mut Func, origins: &mut [Origin], plan: &Plan, nth: usize, after: Ways)
    requires { Sized out.old × EndsIn out.old × (length origins.old ≡ BLOCKS) × (nth < WANTS) }
    ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) }
{
    let (at, then) = (plan.step(2 * nth + 1), plan.step(2 * nth + 2));
    let ways = Ways { on: then, ..after };
    match plan.wants[nth] {
        Want::None => {}
        Want::Kept { test, holds } => ask(out, origins, at, test, holds, ways),
        Want::Within { room, below } => {
            let cond = if below { Cond::Ugt } else { Cond::Uge };
            let fits = int(cond, reg(plan.holder(nth, room)), plan.counter.limit);
            ask(out, origins, at, fits, true, ways);
            if let Room::Rest { end, base } = room {
                let starts = int(Cond::Ule, reg(base), reg(end));
                ask(out, origins, then, starts, true, after);
            }
        }
    }
}

fn ask_wants(out: &mut Func, origins: &mut [Origin], plan: &Plan, after: Ways)
    requires { Sized out.old × EndsIn out.old × (length origins.old ≡ BLOCKS) }
    ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) }
{
    for k in 0..WANTS {
        let on = if k + 1 < WANTS {
            plan.step(2 * k + 3)
        } else {
            after.on
        };
        ask_want(out, origins, plan, k, Ways { on, ..after });
    }
}

/// The loop's head is its front, whose copy tests the limit. The old loop goes round without it.
fn split(turns: &Loop, out: &mut Func, origins: &mut [Origin], twins: &mut Twins, plan: &Plan)
    requires { Turns turns.now × Sized out.old × EndsIn out.old × (length origins.old ≡ BLOCKS) }
    ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) }
{
    let (front, c) = (turns.head, plan.counter);
    turns.copy_turn(out, origins, twins);
    close(turns, out, twins);
    turn_all(turns, out, front, plan.head);
    let old = way_to(out, origins, plan.head);
    let gate = twins.copy[front.id as usize];
    let on = twins.copy[plan.head.id as usize % BLOCKS];
    let cond = if c.rises { Cond::Ult } else { Cond::Ule };
    let stays = int(cond, reg(c.phi), c.limit);
    ask(out, origins, gate, stays, true, Ways { on, old });
    turn(out, plan.step(STEPS - 2), plan.head, gate);
    if let Operand::Reg { .. } = c.limit {
        let few = if plan.waits { 3 * FEW_TURNS } else { FEW_TURNS };
        let is_long = int(Cond::Uge, c.limit, imm(few));
        let on = plan.step(1);
        ask(out, origins, plan.step(0), is_long, true, Ways { on, old });
    }
    ask_wants(out, origins, plan, Ways { on: gate, old });
}

/// Copies the loops in `out`, a copy of `f`.
pub fn copy_loops<'a>(
    f: &'a Func,
    out: &mut Func,
    origins: &mut [Origin],
    analyses: &'a Analyses,
    plans: &Plans,
    twins: &mut Twins,
)
    requires {
        Good f.now
        × Analyzed analyses.now f.now
        × Sized out.old
        × EndsIn out.old
        × (length origins.old ≡ BLOCKS)
    }
    ensures { Grew out.old out.new × (length origins.new ≡ BLOCKS) }
{
    twins.clear(f);
    for k in 0..PLANS {
        if let Some(plan) = &plans.all[k] {
            let head = plan.step(STEPS - 1);
            if has_room(out) && in_order(&analyses.graph, head) {
                split(&Loop { f, analyses, head }, out, origins, twins, plan);
            }
        }
    }
}
