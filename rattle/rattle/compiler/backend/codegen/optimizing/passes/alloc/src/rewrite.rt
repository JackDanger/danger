// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Rewrites the function onto its assignments. A spilled value that is no constant has a current
//! copy in its slot outside its clusters, and a reload left in a free register is reused, in its
//! block and in those that follow. A bundle that is split is in its register where the split says
//! so, and there its slot may be out of date.

mod havoc;
mod naming;
mod numbers;
mod opening;
mod registers;
mod shifts;

ghost { from Rattle.low_func.specs.Named use SignatureFits };
ghost { from Rattle.register_alloc.specs.Input use Calls, Numbered, Shaped };
ghost {
  from Rattle.register_alloc.specs.Ranges use
    CxOk, InBlock, Listed, Ranged, SameLoans, ScratchSized, Stepped
};
ghost { from Rattle.register_alloc.specs.TheConstants use order-POINTS as POINTS };
ghost { from Rattle.wide_low.specs.Grown use Sized };

use crate::assign::SlotEnds;
use crate::carried::Cache;
use crate::clusters::{Cluster, Clusters};
use crate::names::Names;
use crate::occupancy::Occupancy;
use crate::operands::{Operand, Operands};
use crate::order::Order;
use crate::splits::When;
use crate::splitter::Splitter;
use crate::vregs::{Assignment, Kind, VReg, VRegs};
use crate::{Scratch, clusters, operands, vregs};
use ids::{Class, Signatures};
use low_func::regs::Locs;
use low_func::rename::MAX_NAMES;
use low_func::target::{Constant, FuncOf, Machine};
use low_func::{build, regs, rename, rows};
use machine::Reg;
use std::marker::PhantomData;
use wide_low::{Func, Inst, Loc, Term};
pub use registers::spread;

pub struct RewriteCx<'a, M, Op, Cond> {
    vregs: &'a VRegs,
    slots: SlotEnds,
    taken: &'a Occupancy,
    /// The registers reserved for reloads at each point. They are also marked in `fixed`, so that
    /// later rounds do not assign them.
    reserved: &'a mut [u64],
    fixed: &'a mut Occupancy,
    out: &'a mut Func<Op, Cond>,
    /// A reload found no free register, so the output is unusable.
    failed: bool,
    /// A dead havoc, or a bundle that is never live, names the slot after the last one.
    uses_junk_slot: bool,
    /// The point at which the current instruction reads.
    point: u32,
    /// The registers still free where the current instruction reads, and where it writes.
    free_in: u64,
    free_out: u64,
    cache: Cache,
    clusters: &'a Clusters,
    /// The first cluster that is not opened yet. Each register in `open` is held by the cluster in
    /// its row of `holders`.
    next_cluster: usize,
    open: u64,
    holders: [Cluster; 64],
    splitter: &'a Splitter,
    block: ids::Label,
    machine: PhantomData<M>,
}

/// A derive would bound every parameter.
impl<'a, level m, M, Op, Cond> Drop<m> for RewriteCx<'a, M, Op, Cond> {
    ghost dropped = { λ it. Lift {0, m} ((it.out.new ≡ it.out.old) × (it.reserved.new ≡ it.reserved.old) × (it.fixed.new ≡ it.fixed.old)) };

    fn drop(&mut self);
}

impl<'a, M: Machine<Op = Op, Cond = Cond>, Op: Copy, Cond: Copy> RewriteCx<'a, M, Op, Cond> {
    fn new(
        vregs: &'a VRegs,
        slots: SlotEnds,
        taken: &'a Occupancy,
        reserved: &'a mut [u64],
        fixed: &'a mut Occupancy,
        out: &'a mut FuncOf<M>,
        clusters: &'a Clusters,
        splitter: &'a Splitter,
    ) -> Self
        ensures {
            (result.vregs.now ≡ vregs.now)
            × (result.reserved ≡ reserved)
            × (result.fixed ≡ fixed)
            × (result.out ≡ out)
            × (result.slots ≡ slots)
        }
    {
        RewriteCx {
            vregs,
            slots,
            taken,
            reserved,
            fixed,
            out,
            failed: false,
            uses_junk_slot: false,
            point: 0,
            free_in: 0,
            free_out: 0,
            cache: Cache::new(),
            clusters,
            next_cluster: 0,
            open: 0,
            holders: [clusters::NONE; 64],
            splitter,
            block: ids::ENTRY,
            machine: PhantomData,
        }
    }

    fn enter(&mut self, point: u32)
        requires { InBlock self.old × (point + 1 < POINTS) }
        ensures { InBlock self.new × (self.new.point ≡ point) × SameLoans self.old self.new }
    {
        self.point = point;
        self.free_in = self.free_at(point);
        self.free_out = self.free_at(point + 1);
    }

    /// Only a bundle that is never live has neither a register nor a slot.
    fn home(&mut self, b: VReg) -> Loc
        requires { InBlock self.old × (b.id < self.old.vregs.now.count) }
        ensures { Stepped self.old self.new }
    {
        let class = self.vregs.class(b);
        match self.vregs.assigned[b.id as usize] {
            Assignment::Reg { bit } => vregs::register(bit),
            Assignment::Slot { n } => vregs::location(class, n),
            Assignment::Spilled => self.junk_slot(class),
        }
    }

    /// The register of the bundle's open cluster, as a set.
    fn held(&self, b: VReg) -> u64 {
        let mut rest = self.open;
        while rest != 0 {
            let bit = u64::trailing_zeros(rest);
            rest &= rest - 1;
            if bit < 64 && self.holders[bit as usize].bundle.id == b.id {
                return 1 << bit;
            }
        }
        0
    }

    /// Where the bundle is at the current instruction.
    fn assigned(&mut self, b: VReg) -> Loc
        requires { InBlock self.old × (b.id < self.old.vregs.now.count) }
        ensures { Stepped self.old self.new }
    {
        if self.splitter.holds(b, self.block) {
            return vregs::register(self.splitter.splits.of(b).bit);
        }
        let held = self.held(b);
        if held != 0 {
            return vregs::register(u64::trailing_zeros(held));
        }
        self.home(b)
    }

    fn allocated(&mut self, loc: Loc) -> Loc
        requires { InBlock self.old }
        ensures { Stepped self.old self.new }
    {
        match self.vregs.bundle_of(loc) {
            Kind::Physical { .. } | Kind::Stack => loc,
            Kind::Virtual { vreg } => self.assigned(vreg),
        }
    }

    fn push_move(&mut self, dst: Loc, src: Loc)
        requires { InBlock self.old }
        ensures { Stepped self.old self.new }
    {
        build::push(self.out, Inst::Move { dst, src });
    }

    /// A move, but a cheap constant is set where it would come from memory to a register.
    fn load(&mut self, constant: Option<u64>, to: Loc, from: Loc)
        requires { InBlock self.old }
        ensures { Stepped self.old self.new }
    {
        if let (Some(value), Loc::Gpr { reg: dst }) = (constant, to) {
            if is_register(self.vregs, to) && !is_register(self.vregs, from) {
                if let Some(op) = M::setting(Constant { dst, value }) {
                    return build::push_op(self.out, op);
                }
            }
        }
        self.push_move(to, from);
    }

    /// The register that holds the operand, or a temporary that it is loaded into.
    fn reload(&mut self, o: Operand, class: Class, at: Loc, hits: u64) -> u32
        requires {
            InBlock self.old
            × (o.bundle.id < self.old.vregs.now.count)
            × (self.old.point + 2 ≤ POINTS)
            × (hits < 2 ^ 64)
        }
        ensures { Stepped self.old self.new × (result < 64) }
    {
        if hits != 0 {
            return u64::trailing_zeros(hits);
        }
        let bit = self.temporary(class, o.reads, o.writes);
        if o.reads {
            self.load(self.vregs.constant(o.bundle), vregs::register(bit), at);
            self.cache(o.bundle, bit);
        }
        bit
    }

    /// Where the instruction finds the operand. A spilled one that cannot fold is reloaded, and
    /// so is a constant.
    fn place_operand(&mut self, o: Operand) -> Loc
        requires {
            InBlock self.old
            × (o.bundle.id < self.old.vregs.now.count)
            × (self.old.point + 2 ≤ POINTS)
        }
        ensures { Stepped self.old self.new }
    {
        let at = self.assigned(o.bundle);
        let class = self.vregs.class(o.bundle);
        let hits = self.cached_in(o.bundle)
            & usable(
                self.vregs.file(class),
                o.reads,
                o.writes,
                self.free_in,
                self.free_out,
            );
        let folds = o.folds && !self.vregs.is_constant(o.bundle);
        if is_register(self.vregs, at) || (folds && (o.writes || hits == 0)) {
            return at;
        }
        let bit = self.reload(o, class, at, hits);
        self.free_in &= !((o.reads as u64) << bit);
        self.free_out &= !((o.writes as u64) << bit);
        vregs::register(bit)
    }

    fn place_choices(&mut self, os: &Operands, places: &mut [Loc; MAX_NAMES], choices: Choices)
        requires {
            InBlock self.old
            × Listed self.old.vregs.now.count os.now
            × (self.old.point + 2 ≤ POINTS)
        }
        ensures { Stepped self.old self.new }
    {
        for k in 0..os.len {
            let row = os.rows[k];
            if choices_of(row) == choices {
                places[k] = self.place_operand(row);
            }
        }
    }

    /// A place for each row. The operands with the fewest choices go first.
    fn place_all(&mut self, os: &Operands) -> [Loc; MAX_NAMES]
        requires {
            InBlock self.old
            × Listed self.old.vregs.now.count os.now
            × (self.old.point + 2 ≤ POINTS)
        }
        ensures { Stepped self.old self.new }
    {
        let mut places = [Loc::In { nth: 0 }; MAX_NAMES];
        self.place_choices(os, &mut places, Choices::ReadWrite);
        self.place_choices(os, &mut places, Choices::Plain);
        self.place_choices(os, &mut places, Choices::Folding);
        places
    }

    /// A result computed in a register goes to the slot that the bundle lives in.
    fn store_if_spilled(&mut self, dst: Loc, place: Loc)
        requires { InBlock self.old }
        ensures { Stepped self.old self.new }
    {
        if is_register(self.vregs, place) && !is_register(self.vregs, dst) {
            self.push_move(dst, place);
        }
    }

    /// Once the instruction is out, what it wrote reaches the operand's own place.
    fn finish_operand(&mut self, row: Operand, place: Loc)
        requires { InBlock self.old × (row.bundle.id < self.old.vregs.now.count) }
        ensures { Stepped self.old self.new }
    {
        if row.writes {
            let dst = self.assigned(row.bundle);
            self.store_if_spilled(dst, place);
            self.note_write(row.bundle, place);
            shifts::write_through(self, row.bundle);
        }
    }

    /// A move from memory to memory goes through a temporary.
    fn rewrite_move(&mut self, dst: Loc, src: Loc)
        requires { InBlock self.old × (self.old.point + 2 ≤ POINTS) }
        ensures { Stepped self.old self.new }
    {
        let vs = self.vregs;
        let to = self.allocated(dst);
        let mut from = src;
        if let Kind::Virtual { vreg } = vs.bundle_of(src) {
            if vs.is_in(dst, vreg) {
                return;
            }
            let mut o = operands::unused(vreg);
            o.reads = true;
            o.folds = is_register(vs, to);
            from = numbers::place_copied(self, o);
        } else if !is_register(vs, to) && !is_register(vs, src) {
            from = vregs::register(self.temporary(Class::Int, true, false));
            self.push_move(from, src);
        }
        self.load(vs.constant_at(src), to, from);
        if let Kind::Virtual { vreg } = vs.bundle_of(dst) {
            self.note_write(vreg, from);
            shifts::write_through(self, vreg);
        }
    }

    fn rewrite_address(&mut self, before: Reg, at: u32)
        requires { InBlock self.old × (self.old.point + 2 ≤ POINTS) }
        ensures { Stepped self.old self.new }
    {
        let Kind::Virtual { vreg } = self.vregs.bundle_of(Loc::Gpr { reg: before }) else {
            return build::push(self.out, Inst::Address { dst: before, at });
        };
        let mut o = operands::unused(vreg);
        o.writes = true;
        let place = self.place_operand(o);
        if let Loc::Gpr { reg: dst } = place {
            build::push(self.out, Inst::Address { dst, at });
        }
        self.finish_operand(o, place);
    }
}

/// The registers of `file` that are free where the operand is read, if it `reads`, and where it is
/// written, if it `writes`.
fn usable(file: u64, reads: bool, writes: bool, free_in: u64, free_out: u64) -> u64
    ensures { result < 2 ^ 64 }
{
    file & (if reads { free_in } else { file }) & (if writes { free_out } else { file })
}

fn is_register(vs: &VRegs, loc: Loc) -> bool
    requires { Ranged vs.now }
{
    match vs.kind_of(loc) {
        Kind::Physical { .. } => true,
        Kind::Virtual { .. } | Kind::Stack => false,
    }
}

/// The order in which an instruction's operands are placed.
#[derive(Drop, PartialEq, Eq)]
enum Choices {
    ReadWrite,
    Plain,
    Folding,
}

fn choices_of(o: Operand) -> Choices {
    if o.folds {
        Choices::Folding
    } else if o.reads && o.writes {
        Choices::ReadWrite
    } else {
        Choices::Plain
    }
}

/// Places the operands of the function's nth instruction, reloading those that are spilled, emits
/// the operation over its new names, and stores the results that are spilled.
fn rewrite_op<M: Machine>(cx: &mut RewriteCx<M, M::Op, M::Cond>, names: &Names, op: M::Op, nth: u32)
    requires { InBlock cx.old × (cx.old.point + 2 ≤ POINTS) }
    ensures { Stepped cx.old cx.new }
{
    let mut os = Operands::new();
    operands::of_op(cx.vregs, names, nth, M::fold(op), &mut os);
    let places = cx.place_all(&os);
    let r = naming::of_inst(cx.vregs, &os, &places, names, nth);
    build::push_op(cx.out, M::renamed(op, &r));
    for k in 0..os.len {
        cx.finish_operand(os.rows[k], places[k]);
    }
}

fn rewrite_term<M: Machine>(
    sigs: &Signatures,
    f: &FuncOf<M>,
    cx: &mut RewriteCx<M, M::Op, M::Cond>,
    term: &Term<M::Cond>,
    locs: &mut Locs,
) -> Term<M::Cond>
    requires { InBlock cx.old × (cx.old.point + 2 ≤ POINTS) × SignatureFits sigs.now f.now.id }
    ensures { Stepped cx.old cx.new }
{
    let mut os = Operands::new();
    let mut r = rename::Renaming::new();
    regs::term_reads::<M>(sigs, f, term, locs);
    if let Term::Table {
        index,
        base,
        target,
        ..
    } = *term
    {
        operands::of_table(cx.vregs, index, base, target, &mut os);
    } else {
        operands::of_branch(cx.vregs, locs, &mut os);
    }
    let places = cx.place_all(&os);
    naming::add_all(cx.vregs, &os, &places, locs, &mut r);
    regs::term_writes(term, locs);
    naming::add_all(cx.vregs, &os, &places, locs, &mut r);
    // Only a table jump has temporaries. They may overwrite any free register, so nothing cached
    // survives.
    if locs.len > 0 {
        cx.cache.regs = 0;
    }
    rename::term::<M>(&r, term)
}

fn rewrite_inst<M: Machine>(
    cx: &mut RewriteCx<M, M::Op, M::Cond>,
    names: &Names,
    inst: &Inst<M::Op>,
    nth: u32,
    dead: bool,
)
    requires { InBlock cx.old × (cx.old.point + 2 ≤ POINTS) }
    ensures { Stepped cx.old cx.new }
{
    match *inst {
        Inst::Nop | Inst::Call { .. } => build::push(cx.out, *inst),
        Inst::Havoc { dst } => cx.rewrite_havoc(dst, dead),
        Inst::Address { dst, at } => cx.rewrite_address(dst, at),
        Inst::Move { dst, src } => {
            if !dead {
                cx.rewrite_move(dst, src)
            }
        }
        Inst::Op { op } => {
            if !dead {
                if !numbers::is_idle(cx, op) {
                    rewrite_op(cx, names, op, nth)
                }
            } else if let Some(reg) = M::answer(op) {
                cx.rewrite_havoc(Loc::Gpr { reg }, true)
            }
        }
    }
}

fn rewrite_block<M: Machine>(
    f: &FuncOf<M>,
    sigs: &Signatures,
    order: &Order,
    names: &Names,
    cx: &mut RewriteCx<M, M::Op, M::Cond>,
    b: usize,
    locs: &mut Locs,
)
    requires {
        CxOk cx.old.vregs.now cx.old.out.old cx.old.reserved.old
        × Shaped f.now
        × Calls sigs.now f.now
        × Numbered f.now order.now
        × (b < f.now.nblocks)
    }
    ensures { CxOk cx.new.vregs.now cx.new.out.old cx.new.reserved.old × SameLoans cx.old cx.new }
{
    let block = rows::block(f, b);
    let label = ids::Label { id: b as u32 };
    build::start(cx.out, label);
    cx.block = label;
    let mut index = order.starts[b];
    cx.cache.regs &= cx.free_at(2 * index);
    shifts::shift_all(cx, label, When::StoreAtStart);
    shifts::shift_all(cx, label, When::LoadAtStart);
    let mut k = block.insts.first;
    while index + 1 < order.starts[b + 1] {
        let dead = order.dead[index as usize];
        cx.enter(2 * index);
        cx.open_clusters();
        rewrite_inst(cx, names, rows::inst(f, k as usize), k, dead);
        cx.cache.regs &= cx.free_at(2 * index + 1);
        cx.leave_clusters();
        index += 1;
        k += 1;
    }
    cx.enter(2 * index);
    shifts::shift_all(cx, label, When::StoreAtEnd);
    shifts::shift_all(cx, label, When::LoadAtEnd);
    let term = rewrite_term(sigs, f, cx, &block.term, locs);
    cx.cache.regs &= cx.free_at(2 * index + 1);
    let depth = cx.splitter.regions.place(cx.block).depth;
    build::end(cx.out, cx.block, term, depth);
}

/// Returns whether every reload found a register.
pub fn rewrite<M: Machine>(
    f: &FuncOf<M>,
    sigs: &Signatures,
    slots: SlotEnds,
    out: &mut FuncOf<M>,
    s: &mut Scratch,
) -> bool
    requires {
        Shaped f.now
        × Calls sigs.now f.now
        × Numbered f.now s.old.order
        × Ranged s.old.vregs
        × Sized out.old
        × ScratchSized s.old
        × (slots.gprs < 2 ^ 31)
        × (slots.xmms < 2 ^ 31)
    }
    ensures {
        Sized out.new
        × ScratchSized s.new
        × (s.new.order ≡ s.old.order)
        × (s.new.vregs ≡ s.old.vregs)
        × (s.new.queue ≡ s.old.queue)
    }
{
    build::clear::<M>(out, f.id, f.nblocks);
    out.outgoing = f.outgoing;
    out.area = f.area;
    for k in 0..f.ncases {
        build::push_case(out, f.cases[k]);
    }
    let mut locs = Locs::new();
    let order = &s.order;
    let carried = &mut s.carried;
    let mut cx = RewriteCx::<M, M::Op, M::Cond>::new(
        &s.vregs,
        slots,
        &s.taken,
        &mut s.reserved,
        &mut s.fixed,
        out,
        &s.clusters,
        &s.splitter,
    );
    for b in 0..f.nblocks {
        cx.cache = carried.at_start(order, b);
        rewrite_block(f, sigs, order, &s.names, &mut cx, b, &mut locs);
        carried.leave(b, &cx.cache);
    }
    cx.out.nregs = slots.gprs + cx.uses_junk_slot as u32;
    cx.out.nxmms = slots.xmms + cx.uses_junk_slot as u32;
    !cx.failed
}
