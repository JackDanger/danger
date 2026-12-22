// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Live ranges. The input uses a physical register only within one block, so its liveness never
//! crosses a block boundary.

ghost { from Rattle.register_alloc.specs.Input use Calls, DeadOnly, Numbered, Shaped };
ghost {
  from Rattle.register_alloc.specs.Live use
    Bound, Built, Extended, Fresh, Marked, Recording, UntilOk, Walked, Within, WorkGrew
};
ghost { from Rattle.register_alloc.specs.Ranges use Kept, Linked, OriginOk, Ranged, Same };
ghost {
  from Rattle.register_alloc.specs.TheConstants use
    liveness-USE_DEFS as USE_DEFS, order-POINTS as POINTS, vregs-MAX_VREGS as MAX_VREGS
};
ghost { from Rattle.wide_low.specs.TheConstants use BLOCKS };

pub mod base;

use crate::names::{Names, Span};
use crate::order::{Link, Order};
use crate::vregs::{Kind, Origin, VReg, VRegs};
use crate::{occupancy, vregs};
use ids::Signatures;
use low_func::regs::Locs;
use low_func::target::{FuncOf, Machine};
use low_func::{regs, rows};
use wide_low::{BLOCKS, Func, Inst};

const USE_DEFS: usize = wide_limits::REGISTER_USES;

/// A use where the point is even and a definition where it is odd.
#[derive(Clone, Copy)]
pub struct UseDef {
    pub point: u32,
    pub block: u32,
    /// Of a definition, where its value comes from.
    pub origin: Origin,
    pub earlier: Link,
}

#[derive(Drop)]
pub struct Liveness {
    /// The last use or definition of each register.
    pub lasts: [Link; vregs::MAX_VREGS],
    pub use_defs: [UseDef; USE_DEFS],
    pub count: usize,
    /// For each block, the turn of the last register whose walk reached it, and of the last that is
    /// live out of it.
    pub seen: [u32; BLOCKS],
    pub live_out: [u32; BLOCKS],
    pub work: [u32; BLOCKS],
    /// The same as `seen`, for each run of `RUN` blocks.
    pub seen_in_run: [u32; BLOCKS / RUN],
    /// The only way into each later block of the run, and into the block after it, is from the
    /// block before.
    pub is_chain: [bool; BLOCKS / RUN],
    /// The turn of the last register that is live through all of the run.
    pub passed: [u32; BLOCKS / RUN],
}

const RUN: usize = 64;

/// A register's turn, which is not 0.
fn turn_of(v: VReg) -> u32 {
    v.id.wrapping_add(1)
}

impl Liveness {
    /// A table with no room marks `vs` full, and the pass refuses the function.
    fn note_use(&mut self, vs: &mut VRegs, vreg: VReg, point: u32, block: u32, origin: Origin)
        requires { (self.old.count ≤ USE_DEFS) × Ranged vs.old × (vreg.id < vs.old.count) }
        ensures {
            Recording self.old self.new vs.old.count block point origin
            × Ranged vs.new
            × Same vs.old vs.new
            × (self.new.count ≤ USE_DEFS)
        }
    {
        if self.count == USE_DEFS {
            vs.full = true;
            return;
        }
        let earlier = self.lasts[vreg.id as usize];
        let row = self.count as u32;
        self.use_defs[self.count] = UseDef {
            point,
            block,
            origin,
            earlier,
        };
        self.lasts[vreg.id as usize] = Link::To { row };
        self.count += 1;
    }

    fn record(&mut self, vs: &mut VRegs, locs: &Locs, point: u32, block: u32, origin: Origin)
        requires { (self.old.count ≤ USE_DEFS) × Ranged vs.old × (locs.now.len ≤ 272) }
        ensures {
            Recording self.old self.new vs.old.count block point origin
            × Ranged vs.new
            × Same vs.old vs.new
            × (self.new.count ≤ USE_DEFS)
        }
    {
        for k in 0..locs.len {
            if let Kind::Virtual { vreg } = vs.kind_of(locs.locs[k]) {
                self.note_use(vs, vreg, point, block, origin);
            }
        }
    }

    /// Records what an instruction reads at the point, and what it writes at the next one.
    fn record_inst(
        &mut self,
        vs: &mut VRegs,
        names: &Names,
        span: Span,
        point: u32,
        block: u32,
        origin: Origin,
    )
        requires { (self.old.count ≤ USE_DEFS) × Ranged vs.old × (point < POINTS - 1) }
        ensures {
            Recording self.old self.new vs.old.count block (point + 1) origin
            × Ranged vs.new
            × Same vs.old vs.new
            × (self.new.count ≤ USE_DEFS)
        }
    {
        for k in 0..span.all() {
            let vreg = names.at(span, k);
            if vreg.id < vs.count {
                let at = if k < span.reads as u32 {
                    point
                } else {
                    point + 1
                };
                self.note_use(vs, vreg, at, block, origin);
            }
        }
    }

    fn is_in_block(&self, at: Link, b: u32) -> bool
        requires { Linked USE_DEFS at }
    {
        match at {
            Link::To { row } => self.use_defs[row as usize].block == b,
            Link::End => false,
        }
    }

    /// Adds a block to the work list, if there is room.
    fn push_work(&mut self, waiting: usize, block: u32) -> usize
        requires { waiting ≤ BLOCKS }
        ensures { WorkGrew self.old self.new waiting block result }
    {
        if waiting >= BLOCKS {
            return waiting;
        }
        self.work[waiting] = block;
        waiting + 1
    }

    /// The start of the block's run if the register's walk missed all of that run, or else `b`.
    fn past_unseen(&self, v: VReg, b: u32) -> u32
        requires { b < BLOCKS }
        ensures { result ≤ b }
    {
        if self.seen_in_run[b as usize / RUN] == turn_of(v) {
            b
        } else {
            b - b % RUN as u32
        }
    }

    /// From a block that the register is live into, passes the chains before it that don't name it.
    fn past_chains(&mut self, mark: u32, block: u32) -> u32
        requires { block < BLOCKS }
        ensures {
            Marked self.old self.new
            × (self.new.work ≡ self.old.work)
            × (result ≤ block)
            × (result < BLOCKS)
        }
    {
        let mut b = block as usize;
        while b % RUN == 0 && b > 0 {
            let run = b / RUN - 1;
            if !self.is_chain[run] || self.seen_in_run[run] == mark {
                break;
            }
            self.passed[run] = mark;
            self.seen_in_run[run] = mark;
            self.live_out[b - 1] = mark;
            b -= RUN;
            self.seen[b] = mark;
        }
        b as u32
    }

    /// The start of the block's run if the register is live through it, or else `b`.
    fn past_passed(&self, v: VReg, b: u32) -> u32
        requires { b < BLOCKS }
        ensures { result ≤ b }
    {
        if self.passed[b as usize / RUN] == turn_of(v) {
            b - b % RUN as u32
        } else {
            b
        }
    }

    /// Where the register is live out of the block, or not at all.
    fn live_out_until(&self, v: VReg, b: usize, block_end: u32) -> Option<u32>
        requires { (b < BLOCKS) × (block_end ≤ POINTS) }
        ensures { UntilOk POINTS result }
    {
        if self.live_out[b] == turn_of(v) {
            Some(block_end)
        } else {
            None
        }
    }
}

fn clear<O, C>(f: &Func<O, C>, vs: &VRegs, live: &mut Liveness)
    requires { (f.now.nblocks ≤ BLOCKS) × (vs.now.count ≤ MAX_VREGS) }
    ensures { Fresh vs.now.count live.new }
{
    live.count = 0;
    for k in 0..vs.count as usize {
        live.lasts[k] = Link::End;
    }
    for k in 0..f.nblocks {
        live.seen[k] = 0;
        live.seen_in_run[k / RUN] = 0;
        live.live_out[k] = 0;
    }
}

/// Whether the only way into the block is from the one before.
fn follows(order: &Order, b: usize) -> bool {
    let Some(&Link::To { row }) = order.preds.get(b) else {
        return false;
    };
    match order.edges.get(row as usize) {
        Some(edge) => edge.from as usize + 1 == b && matches!(edge.next, Link::End),
        None => false,
    }
}

fn find_chains(order: &Order, nblocks: usize, live: &mut Liveness)
    requires { nblocks ≤ BLOCKS }
    ensures { Marked live.old live.new }
{
    for b in 0..nblocks {
        if b % RUN == 0 {
            live.passed[b / RUN] = 0;
            live.is_chain[b / RUN] = true;
        }
        if b > 0 && !follows(order, b) {
            live.is_chain[(b - 1) / RUN] = false;
        }
    }
}

fn origin_of<M: Machine>(vs: &VRegs, inst: &Inst<M::Op>) -> Origin
    requires {
        (vs.now.gprs ≤ vs.now.count) × (vs.now.count ≤ MAX_VREGS) × (vs.now.files.first ≤ 32)
    }
    ensures { OriginOk vs.now.count result }
{
    match *inst {
        Inst::Move { src, .. } => match vs.kind_of(src) {
            Kind::Virtual { vreg } => Origin::Copy { of: vreg },
            Kind::Physical { .. } | Kind::Stack => Origin::Removable,
        },
        Inst::Havoc { .. } => Origin::Removable,
        Inst::Op { op } => {
            if M::constant(op).is_some() || M::answer(op).is_some() {
                Origin::Removable
            } else {
                Origin::Computed
            }
        }
        Inst::Nop | Inst::Call { .. } | Inst::Address { .. } => Origin::Computed,
    }
}

fn ranges_of(order: &mut Order, live: &mut Liveness, vs: &mut VRegs, v: VReg)
    requires { Built order.old live.old vs.old.count × Ranged vs.old × (v.id < vs.old.count) }
    ensures {
        Ranged vs.new × Kept vs.old vs.new × DeadOnly order.old order.new × Marked live.old live.new
    }
{
    if let Link::To { row } = live.lasts[v.id as usize] {
        let last = live.use_defs[row as usize].block;
        let blocks = propagate(order, live, v, last);
        add_ranges(order, live, vs, v, blocks);
    }
}

/// Gives each virtual register its live ranges, and marks `vs` full if a table has no room.
pub fn virtuals<M: Machine>(
    f: &FuncOf<M>,
    sigs: &Signatures,
    names: &Names,
    order: &mut Order,
    vs: &mut VRegs,
    live: &mut Liveness,
)
    requires { Shaped f.now × Calls sigs.now f.now × Numbered f.now order.old × Ranged vs.old }
    ensures { Numbered f.now order.new × Ranged vs.new × Kept vs.old vs.new }
{
    clear(f, vs, live);
    let mut locs = Locs::new();
    let mut point = 0;
    for b in 0..f.nblocks as u32 {
        let block = rows::block(f, b as usize);
        for k in block.insts.first..block.insts.first + block.insts.len {
            let inst = rows::inst(f, k as usize);
            let origin = origin_of::<M>(vs, inst);
            live.record_inst(vs, names, names.span(k), point, b, origin);
            point += 2;
        }
        regs::term_reads::<M>(sigs, f, &block.term, &mut locs);
        live.record(vs, &locs, point, b, Origin::Computed);
        regs::term_writes(&block.term, &mut locs);
        live.record(vs, &locs, point + 1, b, Origin::Computed);
        point += 2;
    }
    find_chains(order, f.nblocks, live);
    for id in 0..vs.count {
        ranges_of(order, live, vs, VReg { id });
    }
}

/// The first and last blocks that name a register or that it is live out of.
#[derive(Drop)]
struct Extent {
    first: u32,
    last: u32,
}

impl Extent {
    fn widen(&mut self, b: u32)
        ensures { Bound self.old.last b self.new.last }
    {
        if b < self.first {
            self.first = b;
        }
        if b > self.last {
            self.last = b;
        }
    }
}

/// Marks the blocks that `v` is live out of, walking back from each use to the definitions.
/// `last` is the last block that names it.
fn propagate(order: &Order, live: &mut Liveness, v: VReg, last: u32) -> Extent
    requires { Walked order.now live.old v.id last }
    ensures { Marked live.old live.new × Within order.now live.old v.id last result }
{
    let mark = turn_of(v);
    let mut extent = Extent { first: last, last };
    let mut waiting = 0;
    let mut at = live.lasts[v.id as usize];
    while let Link::To { row } = at {
        let u = live.use_defs[row as usize];
        at = u.earlier;
        live.seen[u.block as usize] = mark;
        live.seen_in_run[u.block as usize / RUN] = mark;
        extent.widen(u.block);
        if u.point % 2 == 0 && !live.is_in_block(at, u.block) {
            waiting = live.push_work(waiting, u.block);
        }
    }
    let mut turns = 0;
    while waiting > 0 && turns < BLOCKS {
        turns += 1;
        waiting -= 1;
        let block = live.past_chains(mark, live.work[waiting]);
        extent.widen(block);
        at = order.preds[block as usize];
        while let Link::To { row } = at {
            let edge = order.edges[row as usize];
            let from = edge.from;
            at = edge.next;
            live.live_out[from as usize] = mark;
            extent.widen(from);
            if live.seen[from as usize] != mark {
                live.seen[from as usize] = mark;
                live.seen_in_run[from as usize / RUN] = mark;
                waiting = live.push_work(waiting, from);
            }
        }
    }
    extent
}

fn add_def(order: &mut Order, vs: &mut VRegs, v: VReg, def: UseDef, until: Option<u32>)
    requires {
        Ranged vs.old
        × (v.id < vs.old.count)
        × (def.point + 1 ≤ POINTS)
        × OriginOk vs.old.count def.origin
        × UntilOk POINTS until
    }
    ensures { Ranged vs.new × Kept vs.old vs.new × DeadOnly order.old order.new }
{
    match until {
        Some(end) => vs.prepend(v, def.point, end, def.origin),
        None => match def.origin {
            Origin::Computed => vs.prepend(v, def.point, def.point + 1, def.origin),
            _ => order.dead[(def.point / 2) as usize] = true,
        },
    }
}

/// What a use or definition of the block leaves live before it. What a terminator reads stays live
/// to the block's end, as a table's index must while its two temporaries are written.
fn step_back(
    order: &mut Order,
    vs: &mut VRegs,
    v: VReg,
    u: UseDef,
    until: Option<u32>,
    block_end: u32,
) -> Option<u32>
    requires {
        Ranged vs.old
        × (v.id < vs.old.count)
        × (u.point + 1 ≤ POINTS)
        × (block_end ≤ POINTS)
        × OriginOk vs.old.count u.origin
        × UntilOk POINTS until
    }
    ensures {
        Ranged vs.new × Kept vs.old vs.new × DeadOnly order.old order.new × UntilOk POINTS result
    }
{
    if u.point % 2 == 1 {
        add_def(order, vs, v, u, until);
        return None;
    }
    if until.is_none() {
        if order.dead[(u.point / 2) as usize] {
            return until;
        }
        if u.point + 2 == block_end {
            return Some(block_end);
        }
        return Some(u.point + 1);
    }
    until
}

/// Builds the register's ranges, last block first.
fn add_ranges(order: &mut Order, live: &Liveness, vs: &mut VRegs, v: VReg, extent: Extent)
    requires {
        Extended order.old live.now vs.old.count extent × Ranged vs.old × (v.id < vs.old.count)
    }
    ensures { Ranged vs.new × Kept vs.old vs.new × DeadOnly order.old order.new }
{
    let mut at = live.lasts[v.id as usize];
    let mut b = extent.last + 1;
    while b > extent.first {
        b = live.past_unseen(v, b - 1);
        let block_end = 2 * order.starts[b as usize + 1];
        let mut until = live.live_out_until(v, b as usize, block_end);
        while let Link::To { row } = at {
            let u = live.use_defs[row as usize];
            if u.block != b {
                break;
            }
            at = u.earlier;
            until = step_back(order, vs, v, u, until, block_end);
        }
        b = live.past_passed(v, b);
        if let Some(end) = until {
            vs.prepend(v, 2 * order.starts[b as usize], end, Origin::LiveIn);
        }
    }
}

fn physical(vs: &VRegs, locs: &Locs) -> u64
    requires {
        (vs.now.gprs ≤ vs.now.count)
        × (vs.now.count ≤ MAX_VREGS)
        × (locs.now.len ≤ 272)
        × (vs.now.files.first ≤ 32)
    }
{
    let mut set = 0;
    for k in 0..locs.len {
        if let Kind::Physical { bit } = vs.kind_of(locs.locs[k]) {
            set |= 1 << bit;
        }
    }
    set
}

/// Marks where the input itself uses each physical register, call clobbers included.
pub fn physicals<M: Machine>(
    f: &FuncOf<M>,
    sigs: &Signatures,
    order: &Order,
    vs: &VRegs,
    names: &Names,
    fixed: &mut occupancy::Occupancy,
)
    requires {
        Shaped f.now
        × Calls sigs.now f.now
        × Numbered f.now order.now
        × (vs.now.gprs ≤ vs.now.count)
        × (vs.now.count ≤ MAX_VREGS)
        × (vs.now.files.first ≤ 32)
    }
{
    let mut locs = Locs::new();
    for b in 0..f.nblocks {
        let insts = rows::block(f, b).insts;
        let mut point = 2 * order.starts[b + 1] - 2;
        regs::term_reads::<M>(sigs, f, &rows::block(f, b).term, &mut locs);
        let mut live = physical(vs, &locs) | vs.files.reserved;
        fixed.start_at(point, live);
        fixed.start_at(point + 1, live);
        let mut k = insts.first + insts.len;
        while k > insts.first {
            k -= 1;
            point -= 2;
            if !names.span(k).is_fixed || order.dead[(point / 2) as usize] {
                fixed.start_at(point + 1, live);
                fixed.start_at(point, live);
                continue;
            }
            let inst = rows::inst(f, k as usize);
            regs::writes::<M>(sigs, inst, &mut locs);
            let mut written = physical(vs, &locs);
            if regs::clobbers(sigs, inst) {
                written = !(vs.files.kept | vs.files.reserved);
            }
            fixed.start_at(point + 1, live | written);
            regs::reads::<M>(sigs, inst, &mut locs);
            live = live & !written | physical(vs, &locs) | vs.files.reserved;
            fixed.start_at(point, live);
        }
    }
}
