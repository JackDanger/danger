// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! If-conversion: a branch around a few total instructions becomes a `Select`.

mod bounds;
pub mod checked;
mod costs;
mod counting;
pub mod folds;
pub mod forks;
pub mod idle;
mod keys;
mod loaded;
mod machines;
pub mod maps;
pub mod nests;
mod picking;
mod predicted;
pub mod recurrences;
mod rests;
mod running;
mod savings;
pub mod shared;
mod states;
mod worth;

ghost { from Rattle.mid.specs.Grown use Sized, block_row };
ghost { from Rattle.mid.specs.Shape use Within as Within_ };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS, INSTS };
ghost { from Rattle.mid.types use Term };
ghost { from Rattle.mid_flow.specs.Flow use Flowing, len_at };
ghost { from Rattle.mid_flow.types use graph-Graph as Graph };
ghost { from Rattle.simplify.specs.Bounds.Copying use OnlyListed };
ghost {
  from Rattle.simplify.specs.Flattening use
    ChosenRow, CostFit, Flattened, Found, IsDiamond, OperandFit, PushedTo, Roomy, RowsFit, Shaped,
    input_of, no_phi, no_run, rows_of
};
ghost { from Rattle.simplify.specs.Checks.Hoisting use Fit };
ghost { from Rattle.simplify.specs.Kept use Good, Kept as Kept_, SsaBy };
ghost { from Rattle.simplify.specs.View use Analyzed };
ghost { from Rattle.simplify.types use analyses-Analyses as Analyses };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::analyses::marks::Marks;
use crate::analyses::{Analyses, marks};
use crate::motion::hoist::writes_phi;
use crate::ssa::roles::{Role, Roles};
use crate::walk::threading::{COPIES, Copied, Copies};
pub use bounds::spare;
use costs::{MAX_COST, cost, selects};
use counting::ends_in_count;
pub use counting::spare_picks;
pub use idle::spare_idle;
use ids::{Label, Run};
use machine::Width;
use maps::Maps;
use mid::{BLOCKS, BinOp, Func, INSTS, Inst, LaneOp, Operand, Reg, Term, Test};
use mid_flow::graph::Graph;
use mid_flow::loops::Loops;
use mid_func::build;
use mid_func::lanes::shows_vector;
use mid_func::operand::{reg, same};
use picking::{ends_in_cheap_branch, picks_by_order, picks_numbers};
use recurrences::Recurrences;
pub use savings::has_slow_float;
use worth::{arm_cost, keeps_branch, pays};

/// A branch whose two arms lead to `merge`.
#[derive(Drop)]
struct Diamond {
    from: Label,
    test: Test,
    merge: Label,
    yes: Arm,
    no: Arm,
}

/// The instructions of an arm, and the run that holds its writes of the phi registers of `merge`.
/// An arm that is a bare edge has no instructions, and the branching block holds its writes.
#[derive(Drop)]
struct Arm {
    body: Run,
    inputs: Run,
}

/// The successor of a block with one predecessor and one successor, else the block itself.
fn after(f: &Func, g: &Graph, b: Label) -> Label
    requires { Good f.now × (b.id < f.now.nblocks) }
    ensures {
        (result ≡ b) ⊎ (((block_row f.now b.id).term ≡ Term.Jump result) × (len_at g.now b.id ≡ 1))
    }
{
    if let Term::Jump { to } = f.blocks[b.id as usize].term {
        if g.npreds(b) == 1 {
            return to;
        }
    }
    b
}

fn arm_of(f: &Func, from: Label, to: Label, merge: Label) -> Arm
    requires { Good f.now × (from.id < f.now.nblocks) × (to.id < f.now.nblocks) }
    ensures {
        ((to.id ≡ merge.id)
          × (result.body ≡ no_run)
          × (result.inputs ≡ (block_row f.now from.id).insts))
        ⊎ (¬ (to.id ≡ merge.id)
            × (result.body ≡ (block_row f.now to.id).insts)
            × (result.inputs ≡ result.body))
    }
{
    if to.id == merge.id {
        return Arm {
            body: support::run::EMPTY,
            inputs: f.blocks[from.id as usize].insts,
        };
    }
    let insts = f.blocks[to.id as usize].insts;
    Arm {
        body: insts,
        inputs: insts,
    }
}

/// The diamond that branches at `from`, whatever its arms cost.
fn diamond_at(f: &Func, g: &Graph, from: Label) -> Option<Diamond>
    requires { Good f.now × (from.id < f.now.nblocks) }
    ensures { Found f.now g.now from result }
{
    let Term::Branch { test, yes, no } = f.blocks[from.id as usize].term else {
        return None;
    };
    let merge = if after(f, g, no).id == yes.id {
        yes
    } else {
        after(f, g, yes)
    };
    if yes.id == no.id || (no.id != merge.id && after(f, g, no).id != merge.id) {
        return None;
    }
    Some(Diamond {
        from,
        test,
        merge,
        yes: arm_of(f, from, yes, merge),
        no: arm_of(f, from, no, merge),
    })
}

/// The value that these instructions write to the phi register.
fn input_of(f: &Func, insts: Run, phi: Reg) -> Operand
    requires { Sized f.now × Within_ insts f.now.ninsts }
    ensures { result ≡ input_of (rows_of f.now insts) phi }
{
    let mut k = insts.len;
    while k > 0 {
        k -= 1;
        if let Inst::Move { dst, src } = f.insts[(insts.first + k) as usize] {
            if dst.id == phi.id {
                return src;
            }
        }
    }
    reg(phi)
}

/// If `inst` writes a phi register of `merge`, returns the write that covers both arms, else `Nop`.
fn chosen(f: &Func, roles: &Roles, d: &Diamond, inst: Inst) -> Inst
    requires {
        Sized f.now
        × Within_ d.now.no.inputs f.now.ninsts
        × Fit inst
        × RowsFit f.now d.now.no.inputs false
    }
    ensures { ChosenRow f.now roles.now d.now inst result × CostFit result }
{
    let Inst::Move { dst, src: yes } = inst else {
        return Inst::Nop;
    };
    let Role::Phi { block, .. } = roles.of[dst.id as usize] else {
        return Inst::Nop;
    };
    if block.id == d.merge.id {
        let no = input_of(f, d.no.inputs, dst);
        let test = d.test;
        return if same(yes, no) {
            inst
        } else {
            Inst::Select { test, dst, yes, no }
        };
    }
    Inst::Nop
}

fn reads_phi(roles: &Roles, operand: Operand) -> bool
    requires { OperandFit operand }
    ensures { result ≡ false → no_phi roles.now operand }
{
    match operand {
        Operand::Reg { reg } => roles.is_phi(reg),
        Operand::Imm { .. } => false,
    }
}

/// Pushes all except the writes of phi registers. A speculated `AssumeFits` becomes a `Zext`.
fn push_body(f: &mut Func, roles: &Roles, insts: Run, speculated: bool)
    requires {
        Sized f.old
        × Within_ insts f.old.ninsts
        × (f.old.ninsts + insts.len ≤ INSTS)
        × RowsFit f.old insts speculated
    }
    ensures { PushedTo f.old f.new roles.now insts speculated }
{
    for k in 0..insts.len {
        let mut inst = f.insts[(insts.first + k) as usize];
        if let Inst::AssumeFits { w: from, dst, src } = inst {
            inst = if speculated {
                Inst::Zext { from, dst, src }
            } else {
                inst
            };
        }
        if !writes_phi(roles, &inst) {
            build::push(f, inst);
        }
    }
}

/// Which branches to flatten.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Wanted {
    /// Those that pick nothing before a threaded edge, count or lead to a count, pick by an order,
    /// or pick numbers for a branch flattened in its turn. Threading would copy what follows into
    /// the arms, or join such a branch to another, into one that stays.
    BeforeThreading,
    /// Also those at whose ends no copy starts.
    Unthreaded,
    /// Those that count in short arms, once a series of rounds has ended and no copy is to come.
    Left,
    /// Those in a loop that test floats or search among integers, once whole unrolling has run.
    Unrolled,
}

impl Wanted {
    /// Whether this step may flatten a branch, given whether a copy starts at its ends.
    fn allows(self, is_threaded: bool) -> bool {
        match self {
            Wanted::BeforeThreading => false,
            Wanted::Unthreaded => !is_threaded,
            Wanted::Left | Wanted::Unrolled => true,
        }
    }
}

/// A copy after `merge` serves both arms. Where there is none, a copy for each arm may gain by what
/// the arm knows.
fn goes_before_threading(
    f: &Func,
    g: &Graph,
    roles: &Roles,
    threaded: &Threaded,
    d: &Diamond,
) -> bool
    requires { Good f.now × ((g : Graph) × Shaped f.now g d.now) }
{
    if bounds::fills_vector(f, d.merge) {
        return false;
    }
    if (selects(f, roles, d) == 0 && threaded.is_left(d.merge))
        || picks_by_order(f, roles, d)
        || bounds::picks_bound(f, roles, d)
        || (arm_cost(f, roles, d) <= 1 && bounds::picks_early(f, roles, d))
        || ends_in_count(f, g, roles, d)
        || counting::picks_by_flag(f, roles, d)
    {
        return true;
    }
    let picks = (arm_cost(f, roles, d) == 0 && picks_numbers(f, roles, d))
        || (arm_cost(f, roles, d) <= 1 && bounds::picks_magnitude(f, roles, d));
    picks && ends_in_cheap_branch(f, g, roles, d.merge)
}

/// Whether the table of instructions takes every row that `flatten` may push.
fn has_room_for(f: &Func, d: &Diamond) -> bool
    requires {
        Sized f.now
        × (d.now.from.id < BLOCKS)
        × ((block_row f.now d.now.from.id).insts.len < 2 ^ 24)
        × (d.now.yes.body.len < 2 ^ 24)
        × (d.now.no.body.len < 2 ^ 24)
        × (d.now.yes.inputs.len < 2 ^ 24)
    }
    ensures { T result → Roomy f.now d.now }
{
    let own = f.blocks[d.from.id as usize].insts.len;
    (own + d.yes.body.len + d.no.body.len + d.yes.inputs.len) as usize <= INSTS - f.ninsts
}

/// Each select reads the branch's test after earlier selects wrote their phis. That is safe because
/// in SSA form no terminator reads a phi register.
fn flatten(f: &mut Func, roles: &Roles, d: &Diamond)
    requires {
        Good f.old
        × (d.now.from.id < f.old.nblocks)
        × ((g : Graph) × IsDiamond f.old g roles.now d.now)
        × Roomy f.old d.now
    }
    ensures { Flattened f.old f.new roles.now d.now }
{
    let own = f.blocks[d.from.id as usize].insts;
    build::start(f, d.from);
    push_body(f, roles, own, false);
    push_body(f, roles, d.yes.body, true);
    push_body(f, roles, d.no.body, true);
    for k in 0..d.yes.inputs.len {
        let inst = chosen(f, roles, d, f.insts[(d.yes.inputs.first + k) as usize]);
        match inst {
            Inst::Nop => {}
            _ => build::push(f, inst),
        }
    }
    build::end(f, d.from, Term::Jump { to: d.merge });
}

/// The ends of the edges that get a copy.
#[derive(Drop)]
pub struct Threaded {
    pub leaves: Marks,
    pub starts: Marks,
}

impl Threaded {
    pub fn fill(&mut self, f: &Func, copies: &Copies)
        requires { Good f.now }
    {
        marks::clear(&mut self.leaves, f.nblocks);
        marks::clear(&mut self.starts, f.nblocks);
        let mut k = 0;
        while k < copies.count && k < COPIES {
            self.note(&copies.list[k]);
            k += 1;
        }
    }

    fn note(&mut self, copied: &Copied) {
        self.leaves[copied.from.id as usize % BLOCKS] = true;
        self.starts[copied.to.id as usize % BLOCKS] = true;
    }

    /// Lists the copy too, if there is room.
    pub fn add(&mut self, copies: &mut Copies, copied: Copied)
        ensures { OnlyListed copies.old copies.new }
    {
        if copies.count < COPIES {
            self.note(&copied);
            copies.list[copies.count] = copied;
            copies.count += 1;
        }
    }

    pub fn is_left(&self, b: Label) -> bool {
        self.leaves[b.id as usize % BLOCKS]
    }

    /// Whether a copied edge leaves the block or comes to it.
    fn touches(&self, b: Label) -> bool {
        self.is_left(b) || self.starts[b.id as usize % BLOCKS]
    }

    /// Whether a copy starts at either end of the diamond.
    fn starts_at(&self, d: &Diamond) -> bool {
        self.starts[d.from.id as usize % BLOCKS] || self.starts[d.merge.id as usize % BLOCKS]
    }
}

/// Whether the line may stand for an operation on `f32`, or be its mask.
fn may_be_single(op: LaneOp, w: Width) -> bool {
    let suits = match op {
        LaneOp::Float { .. } => true,
        LaneOp::Each { op } => op == BinOp::And || op == BinOp::Xor,
        _ => false,
    };
    suits && w == Width::W32
}

/// Whether the function works on vectors.
pub fn has_lanes(f: &Func) -> bool
    requires { Good f.now }
{
    for row in 0..f.ninsts {
        if let Inst::Lanes { op, w, .. } = f.insts[row] {
            if !may_be_single(op, w) && shows_vector(&f.insts[row]) {
                return true;
            }
        }
    }
    false
}

/// A decided test leaves an arm as a few blocks in a row.
const MAX_JUMPS: u32 = 4;

/// Where the way from `b` meets another, if its blocks are cheap. Else `b`.
fn past_jumps(f: &Func, g: &Graph, roles: &Roles, b: Label) -> Label
    requires { Good f.now × (b.id < f.now.nblocks) }
    ensures { result.id < f.now.nblocks }
{
    let mut at = b;
    let mut spent = 0;
    for counter in 0..MAX_JUMPS {
        if g.npreds(at) != 1 {
            return at;
        }
        let block = &f.blocks[at.id as usize];
        spent += cost(f, roles, block.insts);
        let Term::Jump { to } = block.term else {
            return b;
        };
        if spent > MAX_COST {
            return b;
        }
        at = to;
    }
    b
}

/// Whether tidying would leave a diamond that is not one yet.
pub fn hides_one(f: &Func, g: &Graph, roles: &Roles) -> bool
    requires { Good f.now × Flowing f.now g.now }
{
    for i in 0..g.norder {
        let from = g.order[i];
        if let Term::Branch { yes, no, .. } = f.blocks[from.id as usize].term {
            let merge = past_jumps(f, g, roles, yes);
            if g.npreds(merge) > 1 && merge.id == past_jumps(f, g, roles, no).id {
                if let None = diamond_at(f, g, from) {
                    return true;
                }
            }
        }
    }
    false
}

/// Flattens the branches of the loops that `maps` names. Returns whether it changed `f`, which is
/// then no longer in SSA form.
pub fn flatten_maps(f: &mut Func, a: &Analyses, roles: &Roles, maps: &Maps) -> bool
    requires { Good f.old × SsaBy f.old a.now roles.now × Analyzed a.now f.old }
    ensures { Kept_ f.old f.new × (result ≡ false → f.new ≡ f.old) }
{
    let mut changed = false;
    for i in 0..a.graph.norder {
        let from = a.graph.order[i];
        if !maps.has(a, from) {
            continue;
        }
        let Some(d) = diamond_at(f, &a.graph, from) else {
            continue;
        };
        if worth::fits_map(f, roles, &d) && has_room_for(f, &d) {
            flatten(f, roles, &d);
            changed = true;
        }
    }
    changed
}

/// Returns whether it changed `f`, which is then no longer in SSA form.
pub fn flatten_all(
    f: &mut Func,
    g: &Graph,
    loops: &Loops,
    roles: &Roles,
    recurrences: &Recurrences,
    wanted: Wanted,
    threaded: &Threaded,
) -> bool
    requires {
        Good f.old
        × ((a : Analyses) × SsaBy f.old a roles.now × Analyzed a f.old × (a.graph ≡ g.now))
    }
    ensures { Kept_ f.old f.new × (result ≡ false → f.new ≡ f.old) }
{
    let lanes = has_lanes(f);
    let mut changed = false;
    for i in 0..g.norder {
        let from = g.order[i];
        let Some(d) = diamond_at(f, g, from) else {
            continue;
        };
        if pays(f, g, loops, roles, recurrences, &d, wanted)
            && has_room_for(f, &d)
            && !keeps_branch(f, g, loops, roles, recurrences, lanes, &d)
            && (wanted.allows(threaded.starts_at(&d))
                || goes_before_threading(f, g, roles, threaded, &d))
        {
            flatten(f, roles, &d);
            changed = true;
        }
    }
    changed
}

/// Whether `flatten_all` may change the function.
pub fn finds(
    f: &Func,
    a: &Analyses,
    roles: &Roles,
    recurrences: &Recurrences,
    wanted: Wanted,
    threaded: &Threaded,
) -> bool
    requires { Good f.now × Analyzed a.now f.now }
{
    let (g, loops, lanes) = (&a.graph, &a.loops, has_lanes(f));
    for i in 0..g.norder {
        let Some(d) = diamond_at(f, g, g.order[i]) else {
            continue;
        };
        if pays(f, g, loops, roles, recurrences, &d, wanted)
            && !keeps_branch(f, g, loops, roles, recurrences, lanes, &d)
            && (wanted.allows(threaded.starts_at(&d))
                || goes_before_threading(f, g, roles, threaded, &d))
        {
            return true;
        }
    }
    false
}
