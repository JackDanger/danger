// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The search for a load at a loop's head of what the turn before stored, or at a join of what a
//! way in stored or loaded. The load moves to the edges into the block, and on such an edge the
//! walk sees the word.

ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.Shape use Within as Within_ };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost { from Rattle.mid_flow.specs.Tree use InOrder };
ghost { from Rattle.simplify.specs.Bounds.Copying use PlansFit };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.View use Analyzed };

pub mod shared;

use crate::analyses::Analyses;
use crate::edit;
use crate::edit::Written;
use ids::{Class, Label, Run};
use machine::{Size, Width};
use mid::{Addr, BLOCKS, Base, BinOp, Func, INSTS, Index, Inst, Operand, Reg, Term};
use mid_func::build;
use mid_func::operand::{reg, same_addr};
use support::{run, word};

/// `reg + by`, modulo 2^64.
#[derive(Clone, Copy)]
struct Sum {
    reg: Reg,
    by: u64,
}

/// How many moves and additions are looked through.
const MAX_STEPS: u32 = 4;

/// What `reg` holds after the first `rows` rows, from what registers held before the run. A walk
/// that stops early answers from what they held at the row where it stopped.
fn value_after(f: &Func, insts: Run, rows: u32, reg: Reg) -> Sum
    requires { Good f.now × Within_ insts f.now.ninsts × (rows ≤ insts.len) }
{
    let mut sum = Sum { reg, by: 0 };
    let mut left = rows;
    let mut steps = 0;
    while left > 0 && steps < MAX_STEPS {
        left -= 1;
        let inst = &f.insts[(insts.first + left) as usize];
        match *inst {
            Inst::Move {
                dst,
                src: Operand::Reg { reg: from },
            } if dst.id == sum.reg.id => {
                sum.reg = from;
                steps += 1;
            }
            Inst::Bin {
                op: BinOp::Add,
                s: Size::S64,
                dst,
                lhs: Operand::Reg { reg: from },
                rhs: Operand::Imm { bits },
            } if dst.id == sum.reg.id => {
                sum.reg = from;
                sum.by = word::add(sum.by, bits);
                steps += 1;
            }
            _ => {
                if let Written::One { dst } = edit::written_by(inst) {
                    if dst.id == sum.reg.id {
                        return sum;
                    }
                }
            }
        }
    }
    sum
}

/// An address as registers from before a run, and a distance.
#[derive(Clone, Copy)]
struct Place {
    base: Option<Reg>,
    index: Option<Reg>,
    scale: u64,
    by: u64,
}

fn place_after(f: &Func, insts: Run, rows: u32, from: Place) -> Place
    requires { Good f.now × Within_ insts f.now.ninsts × (rows ≤ insts.len) }
{
    let mut place = from;
    if let Some(reg) = from.base {
        let sum = value_after(f, insts, rows, reg);
        place.base = Some(sum.reg);
        place.by = word::add(place.by, sum.by);
    }
    if let Some(reg) = from.index {
        let sum = value_after(f, insts, rows, reg);
        place.index = Some(sum.reg);
        place.by = word::add(place.by, word::mul(sum.by, from.scale));
    }
    place
}

fn place_of(addr: Addr) -> Place {
    let mut place = Place {
        base: None,
        index: None,
        scale: 1,
        by: word::unsigned(addr.disp as i64),
    };
    if let Base::Reg { reg } = addr.base {
        place.base = Some(reg);
    }
    if let Index::Scaled { reg, scale } = addr.index {
        place.index = Some(reg);
        place.scale = 1 << (scale as u64);
    }
    place
}

fn same_slot(a: Option<Reg>, b: Option<Reg>) -> bool {
    match a {
        None => match b {
            None => true,
            Some(_) => false,
        },
        Some(x) => match b {
            None => false,
            Some(y) => x.id == y.id,
        },
    }
}

fn same_place(a: Place, b: Place) -> bool {
    same_slot(a.base, b.base) && same_slot(a.index, b.index) && a.scale == b.scale && a.by == b.by
}

/// Whether the block stores at `read`, a place in the registers as the block leaves them.
fn stores_at(f: &Func, b: Label, width: Width, read: Place) -> bool
    requires { Good f.now × (b.id < f.now.nblocks) }
{
    stores_in(f, f.blocks[b.id as usize].insts, NO_ROWS, width, read)
}

const NO_ROWS: Run = Run { first: 0, len: 0 };

/// A longer run is not searched for a store: each store costs a walk back through the run.
const MAX_STORE_ROWS: u32 = 128;

/// Whether the run ends by storing at `read`. A store through another base, a call or a copy may
/// overlap it, so the search stops there. Places are compared as they are before the rows `above`.
fn stores_in(f: &Func, insts: Run, above: Run, width: Width, read: Place) -> bool
    requires { Good f.now × Within_ insts f.now.ninsts × Within_ above f.now.ninsts }
{
    if insts.len > MAX_STORE_ROWS || above.len > MAX_STORE_ROWS {
        return false;
    }
    let left = place_after(f, insts, insts.len, read);
    let wanted = place_after(f, above, above.len, left);
    let mut row = insts.len;
    while row > 0 {
        row -= 1;
        match f.insts[(insts.first + row) as usize] {
            Inst::Store { w, addr, .. } => {
                let own = place_after(f, insts, row, place_of(addr));
                let place = place_after(f, above, above.len, own);
                if w == width && same_place(place, wanted) {
                    return true;
                }
                if !same_slot(place.base, wanted.base) {
                    return false;
                }
            }
            Inst::Call { .. } | Inst::Copy { .. } | Inst::Bulk { .. } => return false,
            _ => {}
        }
    }
    false
}

/// The most pieces of a short copy: 15 bytes go by four.
const MAX_COPY_WORDS: u32 = 4;

/// Whether the rows store as many words as they load, and few.
fn is_short_copy(f: &Func, insts: Run) -> bool
    requires { Good f.now × Within_ insts f.now.ninsts }
{
    let mut loads = 0;
    let mut stores = 0;
    for k in 0..insts.len {
        match f.insts[(insts.first + k) as usize] {
            Inst::Load { .. } => loads += 1,
            Inst::Store { .. } => stores += 1,
            _ => {}
        }
    }
    loads == stores && loads <= MAX_COPY_WORDS
}

/// Whether a way into the block stores at `read`: a latch, if it is a loop's head, and else a short
/// copy into the frame.
fn some_way_stores(f: &Func, a: &Analyses, head: Label, width: Width, read: Place) -> bool
    requires { Good f.now × Analyzed a.now f.now × InOrder a.now.graph head.id }
{
    let is_loop = a.loops.is_head[head.id as usize];
    for k in 0..a.graph.npreds(head) {
        let p = a.graph.pred(head, k);
        let suits = if is_loop {
            a.loops.contains(&a.graph, head, p)
        } else {
            same_slot(read.base, None) && is_short_copy(f, f.blocks[p.id as usize].insts)
        };
        if suits && stores_at(f, p, width, read) {
            return true;
        }
    }
    false
}

/// Whether the run's last store, or a load after it, is of the word at `at`.
fn ends_with(f: &Func, insts: Run, width: Width, at: Addr) -> bool
    requires { Good f.now × Within_ insts f.now.ninsts }
{
    if insts.len > MAX_STORE_ROWS {
        return false;
    }
    let mut row = insts.len;
    while row > 0 {
        row -= 1;
        let inst = f.insts[(insts.first + row) as usize];
        match inst {
            Inst::Load { w, addr, .. } => {
                if w == width && same_addr(addr, at) {
                    return true;
                }
            }
            Inst::Store { w, addr, .. } => return w == width && same_addr(addr, at),
            Inst::Call { .. } | Inst::Copy { .. } | Inst::Bulk { .. } => return false,
            _ => {}
        }
    }
    false
}

fn is_stored(f: &Func, insts: Run, width: Width, at: Addr) -> bool
    requires { Good f.now × Within_ insts f.now.ninsts }
{
    if insts.len > MAX_STORE_ROWS {
        return false;
    }
    for k in 0..insts.len {
        if let Inst::Store { w, addr, .. } = f.insts[(insts.first + k) as usize] {
            if w == width && same_addr(addr, at) {
                return true;
            }
        }
    }
    false
}

/// Whether the block above the join holds the word, and the join's rows write it again, as the
/// length in a `push` after its test for room.
fn is_updated(f: &Func, a: &Analyses, join: Label, insts: Run, width: Width, at: Addr) -> bool
    requires { Good f.now × Within_ insts f.now.ninsts }
{
    let above = a.dom.idom[join.id as usize % BLOCKS];
    if above.id as usize >= f.nblocks {
        return false;
    }
    ends_with(f, f.blocks[above.id as usize].insts, width, at) && is_stored(f, insts, width, at)
}

/// Which loads are looked for.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Carrying {
    /// At a loop's head, what the turn before stored.
    Turns,
    /// At a join, what a short copy into the frame stored.
    Copies,
    /// At a join in a loop, a word that the join updates.
    Updates,
    /// At an arm that several tests lead to, a word that the other arm loads too.
    Shared,
}

/// A load is looked for in this many rows.
const MAX_ROWS: u32 = 40;

fn writes(inst: &Inst, slot: Option<Reg>) -> bool {
    match edit::written_by(inst) {
        Written::One { dst } => same_slot(Some(dst), slot),
        _ => false,
    }
}

/// Whether none of the first `rows` rows writes a register of the place.
fn stands(f: &Func, insts: Run, rows: u32, place: Place) -> bool
    requires { Good f.now × Within_ insts f.now.ninsts × (rows ≤ insts.len) }
{
    for k in 0..rows {
        let inst = &f.insts[(insts.first + k) as usize];
        if writes(inst, place.base) || writes(inst, place.index) {
            return false;
        }
    }
    true
}

/// A load of a loop's head or a join that moves to the edges into the block.
#[derive(Clone, Copy)]
pub struct Load {
    /// Its row, counted from the block's first, in a copy that has dropped each `Nop`.
    pub at: u32,
    pub w: Width,
    pub dst: Reg,
    pub addr: Addr,
    pub class: Class,
    /// The new register that takes what the load gives, once it is made.
    pub held: Reg,
}

/// The load that moves out of each block, if any. `carried_check` takes none of it on trust.
#[derive(Drop)]
pub struct Plans {
    pub of: [Option<Load>; BLOCKS],
}

impl Plans {
    /// Forgets the plans of the first `nblocks` blocks.
    pub fn clear(&mut self, nblocks: usize)
        requires { PlansFit self.old × (nblocks ≤ BLOCKS) }
        ensures { PlansFit self.new }
    {
        for b in 0..nblocks {
            self.of[b] = None;
        }
    }

    /// Forgets those of the blocks from `first` on, up to `nblocks`.
    pub fn clear_from(&mut self, first: usize, nblocks: usize)
        requires { PlansFit self.old × (nblocks ≤ BLOCKS) }
        ensures { PlansFit self.new }
    {
        for b in first..nblocks {
            self.of[b] = None;
        }
    }
}

/// The load in the block that reads what a way into it holds.
pub fn find(f: &Func, a: &Analyses, head: Label, kind: Carrying) -> Option<Load>
    requires { Good f.now × Analyzed a.now f.now × InOrder a.now.graph head.id }
{
    load_in(f, a, head, f.blocks[head.id as usize].insts, kind)
}

/// How many rows before `row` a copy of the block keeps.
fn kept_before(f: &Func, insts: Run, row: u32) -> u32
    requires { Good f.now × Within_ insts f.now.ninsts × (row ≤ insts.len) }
{
    let mut kept = 0u32;
    for k in 0..row {
        match f.insts[(insts.first + k) as usize] {
            Inst::Nop => {}
            _ => kept = kept.saturating_add(1),
        }
    }
    kept
}

fn is_held(
    f: &Func,
    a: &Analyses,
    head: Label,
    insts: Run,
    kind: Carrying,
    width: Width,
    at: Addr,
) -> bool
    requires {
        Good f.now × Analyzed a.now f.now × InOrder a.now.graph head.id × Within_ insts f.now.ninsts
    }
{
    match kind {
        Carrying::Turns | Carrying::Copies => some_way_stores(f, a, head, width, place_of(at)),
        Carrying::Updates => is_updated(f, a, head, insts, width, at),
        Carrying::Shared => shared::is_shared(f, &a.graph, head, width, at),
    }
}

fn load_in(f: &Func, a: &Analyses, head: Label, insts: Run, kind: Carrying) -> Option<Load>
    requires {
        Good f.now × Analyzed a.now f.now × InOrder a.now.graph head.id × Within_ insts f.now.ninsts
    }
{
    let mut row = 0;
    while row < insts.len && row < MAX_ROWS {
        match f.insts[(insts.first + row) as usize] {
            Inst::Load { w, dst, addr } => {
                if stands(f, insts, row, place_of(addr))
                    && is_held(f, a, head, insts, kind, w, addr)
                {
                    return Some(Load {
                        at: kept_before(f, insts, row),
                        w,
                        dst,
                        addr,
                        class: f.classes[dst.id as usize],
                        held: dst,
                    });
                }
            }
            Inst::Store { .. } | Inst::Call { .. } | Inst::Copy { .. } | Inst::Bulk { .. } => {
                return None;
            }
            _ => {}
        }
        row += 1;
    }
    None
}

/// Turns the load of the block into a move from `held`.
fn put_move(f: &mut Func, b: usize, load: Load, held: Reg)
    requires { Sized f.old × (b < BLOCKS) }
    ensures { Sized f.new }
{
    let insts = f.blocks[b].insts;
    if !run::within(insts, INSTS) {
        return;
    }
    if load.at >= insts.len {
        return;
    }
    f.insts[(insts.first + load.at) as usize] = Inst::Move {
        dst: load.dst,
        src: reg(held),
    };
}

/// Lets `held` stand for what the block's load gives.
pub fn hold(f: &mut Func, plans: &mut Plans, b: usize, load: Load, held: Reg)
    requires { Sized f.old × (b < BLOCKS) × PlansFit plans.old }
    ensures { Sized f.new × PlansFit plans.new }
{
    put_move(f, b, load, held);
    plans.of[b] = Some(Load {
        at: load.at,
        w: load.w,
        dst: load.dst,
        addr: load.addr,
        class: load.class,
        held,
    });
}

/// Takes a new register for what the block's load gives.
fn replace_load(f: &mut Func, plans: &mut Plans, b: usize)
    requires { Sized f.old × (b < BLOCKS) × PlansFit plans.old }
    ensures { Sized f.new × PlansFit plans.new }
{
    if let Some(load) = plans.of[b] {
        let held = build::fresh(f, load.class);
        hold(f, plans, b, load, held);
    }
}

/// Gives an empty block the load of the head that it jumps to.
fn load_before(f: &mut Func, plans: &Plans, b: usize)
    requires { Sized f.old × (b < BLOCKS) × PlansFit plans.now }
    ensures { Sized f.new }
{
    if f.blocks[b].insts.len != 0 {
        return;
    }
    if let Term::Jump { to } = f.blocks[b].term {
        if (to.id as usize) < f.nblocks {
            if let Some(load) = plans.of[to.id as usize] {
                let label = Label { id: b as u32 };
                build::start(f, label);
                build::push(
                    f,
                    Inst::Load {
                        w: load.w,
                        dst: load.held,
                        addr: load.addr,
                    },
                );
                build::end(f, label, Term::Jump { to });
            }
        }
    }
}

/// Moves each planned load to the empty blocks before its head.
pub fn move_loads(f: &mut Func, plans: &mut Plans)
    requires { Sized f.old × PlansFit plans.old }
    ensures { Sized f.new × PlansFit plans.new }
{
    for b in 0..f.nblocks {
        replace_load(f, plans, b);
    }
    for b in 0..f.nblocks {
        load_before(f, plans, b);
    }
}
