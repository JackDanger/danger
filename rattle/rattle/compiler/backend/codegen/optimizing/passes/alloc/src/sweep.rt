// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A last walk over the allocated function. A read goes to the first register that holds its value,
//! which shortens chains of moves. A move or a constant is dropped where it repeats or where
//! nothing reads it, and so is an unread store to one of the first 64 slots of each kind.

pub mod values;

ghost { from Rattle.low_func.specs.Named use CallFits, SignatureFits };
ghost { from Rattle.wide_low.specs.Grown use Sized };
ghost { from Rattle.wide_low.specs.TheConstants use BLOCKS, INSTS };

use crate::order::{EDGES, Link, Order};
use crate::vregs::Files;
use ids::{FNS, Signatures};
use low_func::regs::Locs;
use low_func::rename::Renaming;
use low_func::target::{FuncOf, Machine};
use low_func::{regs, rows, shape};
use support::run;
use values::{NO_PLACE, Places, Values};
use wide_low::{BLOCKS, INSTS, Inst, Loc, Term};

/// Sets of places of one kind.
#[derive(Clone, Copy)]
pub struct Flow {
    /// Read in the block before any write there.
    pub uses: u64,
    /// Written in the block.
    pub kills: u64,
    pub live_out: u64,
    /// The block is on the work list.
    pub waits: bool,
}

const STILL: Flow = Flow {
    uses: 0,
    kills: 0,
    live_out: 0,
    waits: false,
};

impl Flow {
    fn live_in(self) -> u64 {
        self.uses | self.live_out & !self.kills
    }

    fn step(&mut self, reads: u64, writes: u64) {
        self.uses |= reads & !self.kills;
        self.kills |= writes;
    }

    /// Goes one instruction further back.
    fn step_back(&mut self, reads: u64, writes: u64) {
        self.uses = self.uses & !writes | reads;
        self.kills |= writes;
    }
}

/// Whether a call leaves the place as it was: a saved register or a slot.
fn outlasts_a_call<M: Machine>(loc: Loc) -> bool {
    match loc {
        Loc::Gpr { reg } => M::is_kept(reg.n) || reg.n >= M::first_virtual(),
        Loc::Xmm { .. } | Loc::In { .. } | Loc::Out { .. } => false,
    }
}

fn is_same(a: Loc, b: Loc) -> bool {
    match (a, b) {
        (Loc::Gpr { reg }, Loc::Gpr { reg: other }) => reg.n == other.n,
        (Loc::Xmm { xmm }, Loc::Xmm { xmm: other }) => xmm.n == other.n,
        _ => false,
    }
}

/// Whether the instruction does the same before a call as after it.
fn passes_a_call<M: Machine>(inst: Inst<M::Op>) -> bool {
    match inst {
        Inst::Nop => true,
        Inst::Move { dst, src } => {
            is_same(dst, src) || outlasts_a_call::<M>(dst) && outlasts_a_call::<M>(src)
        }
        Inst::Op { .. } | Inst::Call { .. } | Inst::Havoc { .. } | Inst::Address { .. } => false,
    }
}

/// Where only restores of saved registers lie between a call and the return, the call goes last,
/// so that layout can make it a jump.
fn sink_last_call<M: Machine>(sigs: &Signatures, out: &mut FuncOf<M>, b: usize)
    requires { Sized out.old × (b < BLOCKS) }
    ensures { Sized out.new }
{
    let block = rows::block(out, b);
    let insts = block.insts;
    let Term::Ret = block.term else {
        return;
    };
    if !run::within(insts, INSTS) {
        return;
    }
    let end = (insts.first + insts.len) as usize;
    let mut k = end;
    while k > insts.first as usize && passes_a_call::<M>(*rows::inst(out, k - 1)) {
        k -= 1;
    }
    if k == insts.first as usize {
        return;
    }
    let call = *rows::inst(out, k - 1);
    if let Inst::Call { callee } = call
        && (out.area == 0 || sigs.leaves[callee.id as usize % FNS])
    {
        for row in k..end {
            out.insts[row - 1] = *rows::inst(out, row);
        }
        out.insts[end - 1] = call;
    }
}

/// The line goes to a later row, where only dropped lines lie between.
fn move_line<M: Machine>(out: &mut FuncOf<M>, from: usize, to: usize)
    requires { Sized out.old × (from < INSTS) × (to < INSTS) }
    ensures { Sized out.new × (out.new.id ≡ out.old.id) }
{
    out.insts[to] = *rows::inst(out, from);
    out.insts[from] = Inst::Nop;
}

/// The line before a call comes up to it, so that layout sees a load in line and what makes its
/// address side by side.
fn close_up<M: Machine>(out: &mut FuncOf<M>, b: usize)
    requires { Sized out.old × (b < BLOCKS) }
    ensures { Sized out.new × (out.new.id ≡ out.old.id) }
{
    let insts = rows::block(out, b).insts;
    if !run::within(insts, INSTS) {
        return;
    }
    let mut last = insts.first as usize;
    for row in insts.first as usize..(insts.first + insts.len) as usize {
        let inst = *rows::inst(out, row);
        if let Inst::Nop = inst {
            continue;
        }
        if last + 1 < row && matches!(inst, Inst::Call { .. }) {
            move_line::<M>(out, last, row - 1);
        }
        last = row;
    }
}

/// What the blocks do to the places of one kind.
#[derive(Drop)]
pub struct Flows {
    pub rows: [Flow; BLOCKS],
    pub work: [u32; BLOCKS],
    pub waiting: usize,
}

/// A block's set grows at most 64 times, and each time it waits once more.
const TURNS: usize = 65 * BLOCKS;

impl Flows {
    fn wait(&mut self, b: usize)
        requires { b < BLOCKS }
    {
        if !self.rows[b].waits && self.waiting < BLOCKS {
            self.rows[b].waits = true;
            self.work[self.waiting] = b as u32;
            self.waiting += 1;
        }
    }

    /// Hands what is live into the block to those before it. Those from `done` on wait again if
    /// that was news.
    fn hand_back(&mut self, order: &Order, b: usize, done: usize)
        requires { b < BLOCKS }
    {
        let live = self.rows[b].live_in();
        let mut at = order.preds[b];
        let mut left = EDGES;
        while let Link::To { row } = at {
            if left == 0 {
                break;
            }
            left -= 1;
            let edge = order.edges[row as usize % EDGES];
            at = edge.next;
            let from = edge.from as usize % BLOCKS;
            let is_news = live & !self.rows[from].live_out != 0;
            self.rows[from].live_out |= live;
            if is_news && from >= done {
                self.wait(from);
            }
        }
    }

    /// Returns whether liveness settled. The blocks take their first turns from the last one back,
    /// and what they change behind them is finished before the next.
    fn settle(&mut self, order: &Order, nblocks: usize) -> bool
        requires { nblocks ≤ BLOCKS }
    {
        let mut left = TURNS;
        let mut b = nblocks;
        self.waiting = 0;
        while b > 0 {
            b -= 1;
            self.hand_back(order, b, b);
            while self.waiting > 0 && left > 0 {
                left -= 1;
                self.waiting -= 1;
                let again = self.work[self.waiting % BLOCKS] as usize % BLOCKS;
                self.rows[again].waits = false;
                self.hand_back(order, again, b);
            }
        }
        self.waiting == 0
    }
}

/// The kinds of places whose dead stores go.
#[derive(Clone, Copy)]
struct Kinds {
    words: bool,
    vectors: bool,
}

/// Whether only the block before it in the table enters the block, by a terminator that writes
/// nothing, so that what was known there still holds.
fn goes_on<M: Machine>(order: &Order, out: &FuncOf<M>, b: usize) -> bool
    requires { Sized out.now × (b < BLOCKS) }
{
    let Link::To { row } = order.preds[b] else {
        return false;
    };
    let edge = order.edges[row as usize % EDGES];
    let Link::End = edge.next else {
        return false;
    };
    if b == 0 || edge.from as usize != b - 1 {
        return false;
    }
    match rows::block(out, b - 1).term {
        Term::Jmp { .. } | Term::Jcc { .. } | Term::JccEither { .. } => true,
        Term::Table { .. } | Term::Ret | Term::Trap => false,
    }
}

#[derive(Drop)]
pub struct Sweep {
    pub files: Files,
    pub values: Values,
    pub registers: Flows,
    pub words: Flows,
    pub vectors: Flows,
    pub reads: Locs,
    pub writes: Locs,
}

/// Whether all that the instruction does is set places that are not live.
fn is_unread<M: Machine>(inst: &Inst<M::Op>, written: u64, live: u64) -> bool {
    let is_plain = match *inst {
        Inst::Move { .. } => true,
        Inst::Op { op } => M::constant(op).is_some(),
        Inst::Nop | Inst::Call { .. } | Inst::Havoc { .. } | Inst::Address { .. } => false,
    };
    is_plain && written != 0 && written & live == 0
}

impl Sweep {
    fn places_of(&self, locs: &Locs) -> Places
        requires { locs.now.len ≤ 272 }
    {
        let mut found = NO_PLACE;
        for k in 0..locs.len {
            found.add(self.files, locs.locs[k]);
        }
        found
    }

    fn read_by<M: Machine>(&mut self, sigs: &Signatures, inst: &Inst<M::Op>) -> Places
        requires { CallFits sigs.now inst.now }
    {
        if let Inst::Move { src, .. } = *inst {
            let mut found = NO_PLACE;
            found.add(self.files, src);
            return found;
        }
        regs::reads::<M>(sigs, inst, &mut self.reads);
        self.places_of(&self.reads)
    }

    /// A call of other code writes each register that it need not keep, and no slot.
    fn written_by<M: Machine>(&mut self, sigs: &Signatures, inst: &Inst<M::Op>) -> Places
        requires { CallFits sigs.now inst.now }
    {
        if let Inst::Move { dst, .. } = *inst {
            let mut found = NO_PLACE;
            found.add(self.files, dst);
            return found;
        }
        regs::writes::<M>(sigs, inst, &mut self.writes);
        let mut found = self.places_of(&self.writes);
        if regs::clobbers(sigs, inst) {
            found.registers = !self.files.kept;
        }
        found
    }

    fn read_at_end<M: Machine>(&mut self, sigs: &Signatures, out: &FuncOf<M>, b: usize) -> Places
        requires { SignatureFits sigs.now out.now.id × (b < BLOCKS) }
    {
        regs::term_reads::<M>(sigs, out, &rows::block(out, b).term, &mut self.reads);
        self.places_of(&self.reads)
    }

    /// Reads each operand from the first register that holds it, unless the operation also writes
    /// it. Returns nothing where all stay. `reads` and `writes` are left as of `op`.
    fn forward_op<M: Machine>(&mut self, sigs: &Signatures, inst: &Inst<M::Op>) -> Option<M::Op>
        requires { CallFits sigs.now inst.now }
        ensures { (self.new.reads.len ≤ 272) × (self.new.writes.len ≤ 272) }
    {
        regs::reads::<M>(sigs, inst, &mut self.reads);
        regs::writes::<M>(sigs, inst, &mut self.writes);
        let Inst::Op { op } = *inst else {
            return None;
        };
        let mut names = Renaming::new();
        let mut any = false;
        for k in 0..self.reads.len {
            let loc = self.reads.locs[k];
            if !values::lists(self.files, &self.writes, loc) {
                let holder = self.values.first_holder(self.files, loc);
                any |= holder.is_some();
                names.add(loc, holder.unwrap_or(loc));
            }
        }
        self.values.write_all(self.files, &self.writes);
        if any {
            Some(M::renamed(op, &names))
        } else {
            None
        }
    }

    /// Whether the register holds the constant already. Where another holds it, reads go there, and
    /// nothing may be left to read this one.
    fn is_set<M: Machine>(&mut self, op: M::Op, flow: &mut Flow) -> bool {
        let Some(constant) = M::constant(op) else {
            return false;
        };
        let dst = Loc::Gpr { reg: constant.dst };
        let is_set = self.values.set_number(self.files, dst, constant.value);
        if !is_set {
            flow.step(0, values::set_of(self.files, dst));
        }
        is_set
    }

    /// Returns false at a call whose signature is out of range, which the input does not have.
    fn forward<M: Machine>(
        &mut self,
        sigs: &Signatures,
        out: &mut FuncOf<M>,
        k: usize,
        flow: &mut Flow,
    ) -> bool
        requires { Sized out.old × (k < INSTS) }
        ensures { Sized out.new × (out.new.id ≡ out.old.id) }
    {
        let inst = rows::inst(out, k);
        if !shape::inst_fits(sigs, inst) {
            return false;
        }
        match *inst {
            Inst::Nop => {}
            Inst::Move { dst, src } => match self.values.copy(self.files, dst, src) {
                Some(from) => {
                    out.insts[k] = Inst::Move { dst, src: from };
                    flow.step(
                        values::set_of(self.files, from),
                        values::set_of(self.files, dst),
                    );
                }
                None => out.insts[k] = Inst::Nop,
            },
            Inst::Op { op } if M::constant(op).is_some() => {
                if self.is_set::<M>(op, flow) {
                    out.insts[k] = Inst::Nop;
                }
            }
            Inst::Op { .. } => {
                let renamed = self.forward_op::<M>(sigs, inst);
                let writes = self.places_of(&self.writes).registers;
                if let Some(op) = renamed {
                    out.insts[k] = Inst::Op { op };
                    regs::reads::<M>(sigs, rows::inst(out, k), &mut self.reads);
                }
                flow.step(self.places_of(&self.reads).registers, writes);
            }
            Inst::Call { .. } if !regs::clobbers(sigs, inst) => {
                let reads = self.read_by::<M>(sigs, inst);
                regs::writes::<M>(sigs, inst, &mut self.writes);
                self.values.write_all(self.files, &self.writes);
                flow.step(reads.registers, self.places_of(&self.writes).registers);
            }
            Inst::Call { .. } => {
                self.values.call(self.files);
                let reads = self.read_by::<M>(sigs, inst);
                flow.step(reads.registers, !self.files.kept);
            }
            Inst::Havoc { .. } | Inst::Address { .. } => {
                regs::writes::<M>(sigs, inst, &mut self.writes);
                self.values.write_all(self.files, &self.writes);
                flow.step(0, self.places_of(&self.writes).registers);
            }
        }
        true
    }

    fn forward_block<M: Machine>(
        &mut self,
        sigs: &Signatures,
        out: &mut FuncOf<M>,
        b: usize,
        goes_on: bool,
    ) -> bool
        requires { Sized out.old × SignatureFits sigs.now out.old.id × (b < BLOCKS) }
        ensures { Sized out.new × SignatureFits sigs.now out.new.id }
    {
        let insts = rows::block(out, b).insts;
        let mut flow = STILL;
        if !goes_on {
            self.values.start();
        }
        if !run::within(insts, INSTS) {
            return false;
        }
        for k in insts.first..insts.first + insts.len {
            if !self.forward::<M>(sigs, out, k as usize, &mut flow) {
                return false;
            }
        }
        let reads = self.read_at_end::<M>(sigs, out, b);
        flow.step(reads.registers, 0);
        self.registers.rows[b] = flow;
        true
    }

    /// Drops what sets registers that are not live, if that `is_known`, and notes what the rest of
    /// the block does to slots.
    fn drop_unread<M: Machine>(
        &mut self,
        sigs: &Signatures,
        out: &mut FuncOf<M>,
        b: usize,
        is_known: bool,
    ) -> bool
        requires { Sized out.old × SignatureFits sigs.now out.old.id × (b < BLOCKS) }
        ensures { Sized out.new × SignatureFits sigs.now out.new.id }
    {
        let insts = rows::block(out, b).insts;
        let end = self.read_at_end::<M>(sigs, out, b);
        let always = self.files.reserved;
        let mut live = self.registers.rows[b].live_out | end.registers | always;
        let mut words = STILL;
        let mut vectors = STILL;
        words.uses = end.words;
        vectors.uses = end.vectors;
        if !run::within(insts, INSTS) {
            return false;
        }
        let mut k = insts.first + insts.len;
        while k > insts.first {
            k -= 1;
            let inst = rows::inst(out, k as usize);
            if !shape::inst_fits(sigs, inst) {
                return false;
            }
            let written = self.written_by::<M>(sigs, inst);
            if is_known && is_unread::<M>(inst, written.registers, live) {
                out.insts[k as usize] = Inst::Nop;
            } else {
                let read = self.read_by::<M>(sigs, inst);
                live = live & !written.registers | read.registers | always;
                words.step_back(read.words, written.words);
                vectors.step_back(read.vectors, written.vectors);
            }
        }
        self.words.rows[b] = words;
        self.vectors.rows[b] = vectors;
        true
    }

    /// Drops each store to one of the first 64 slots of these kinds that nothing reads. One walk
    /// serves both kinds, since a row that goes names no slot of the other kind (`MoveOk`). If one
    /// did, more rows would go, which is still sound.
    fn drop_spills<M: Machine>(
        &mut self,
        sigs: &Signatures,
        kinds: Kinds,
        out: &mut FuncOf<M>,
        b: usize,
    )
        requires { Sized out.old × SignatureFits sigs.now out.old.id × (b < BLOCKS) }
        ensures { Sized out.new × SignatureFits sigs.now out.new.id }
    {
        let insts = rows::block(out, b).insts;
        let writes_words = kinds.words && self.words.rows[b].kills != 0;
        let writes_vectors = kinds.vectors && self.vectors.rows[b].kills != 0;
        if !run::within(insts, INSTS) || !writes_words && !writes_vectors {
            return;
        }
        let end = self.read_at_end::<M>(sigs, out, b);
        let mut words = self.words.rows[b].live_out | end.words;
        let mut vectors = self.vectors.rows[b].live_out | end.vectors;
        let mut k = insts.first + insts.len;
        while k > insts.first {
            k -= 1;
            let inst = rows::inst(out, k as usize);
            if !shape::inst_fits(sigs, inst) {
                return;
            }
            let written = self.written_by::<M>(sigs, inst);
            if writes_words && is_unread::<M>(inst, written.words, words)
                || writes_vectors && is_unread::<M>(inst, written.vectors, vectors)
            {
                out.insts[k as usize] = Inst::Nop;
            } else {
                let read = self.read_by::<M>(sigs, inst);
                words = words & !written.words | read.words;
                vectors = vectors & !written.vectors | read.vectors;
            }
        }
    }

    /// `order` has the edges of the function before allocation, which are those of `out`.
    pub fn run<M: Machine>(
        &mut self,
        sigs: &Signatures,
        order: &Order,
        files: Files,
        out: &mut FuncOf<M>,
    )
        requires { Sized out.old }
        ensures { Sized out.new }
    {
        self.files = files;
        if !shape::signature_fits(sigs, out.id) {
            return;
        }
        let nblocks = out.nblocks;
        for b in 0..nblocks {
            let goes_on = goes_on::<M>(order, out, b);
            if !self.forward_block::<M>(sigs, out, b, goes_on) {
                return;
            }
        }
        let is_known = self.registers.settle(order, nblocks);
        for b in 0..nblocks {
            if !self.drop_unread::<M>(sigs, out, b, is_known) {
                return;
            }
        }
        let kinds = Kinds {
            words: out.nregs > files.first && self.words.settle(order, nblocks),
            vectors: out.nxmms > files.first && self.vectors.settle(order, nblocks),
        };
        for b in 0..nblocks {
            self.drop_spills::<M>(sigs, kinds, out, b);
            close_up::<M>(out, b);
        }
        for b in 0..nblocks {
            sink_last_call::<M>(sigs, out, b);
        }
    }
}
