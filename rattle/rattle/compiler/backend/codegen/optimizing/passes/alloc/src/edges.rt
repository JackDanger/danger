// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A register that one block reads, and that is written on every edge into that block, is written
//! in the empty block of an edge and not before the branch. It then runs only on that edge, and
//! clashes with nothing that is live on the other. The copy also gets the moves of `passed`.

mod passed;

ghost { from Rattle.register_alloc.specs.Input use Calls, Shaped };
ghost { from Rattle.register_alloc.specs.Ranges use Ranged };
ghost { from Rattle.wide_low.specs.Grown use Grew, Sized };

use crate::graph::row;
use crate::names::{Names, Span};
use crate::order::{EDGES, Link, Order};
use crate::vregs::{Kind, MAX_VREGS, VReg, VRegs};
use ids::{Label, Signatures};
use low_func::regs::Locs;
use low_func::target::{FuncOf, Machine};
use low_func::{build, regs, rows};
use wide_low::{BLOCKS, INSTS, Inst, Loc, Term};

#[derive(Clone, Copy)]
pub enum Readers {
    None,
    /// One read, which comes before any write in its block.
    One { block: Label },
    Many,
}

/// What is known of a register.
#[derive(Clone, Copy)]
pub struct Usage {
    pub readers: Readers,
    /// The last block in which the walk met a write.
    pub written_in: Option<Label>,
    /// The edges into the block that reads it from a block that writes it.
    pub fed: u32,
}

const UNUSED: Usage = Usage {
    readers: Readers::None,
    written_in: None,
    fed: 0,
};

#[derive(Drop)]
pub struct Edges {
    pub usages: [Usage; MAX_VREGS],
    pub npreds: [u32; BLOCKS],
    /// The block to which the instruction goes.
    pub sunk: [Option<Label>; INSTS],
    /// Whether some instruction goes to the block.
    pub takes: [bool; BLOCKS],
}

fn same(a: Option<Label>, b: Option<Label>) -> bool {
    match (a, b) {
        (Some(x), Some(y)) => x.id == y.id,
        (None, None) => true,
        (Some(_), None) | (None, Some(_)) => false,
    }
}

fn virtual_of(vs: &VRegs, loc: Loc) -> Option<VReg>
    requires { Ranged vs.now }
{
    match vs.kind_of(loc) {
        Kind::Virtual { vreg } => Some(vreg),
        Kind::Physical { .. } | Kind::Stack => None,
    }
}

/// The register that a move, a constant or a havoc writes.
fn plainly_written<M: Machine>(vs: &VRegs, inst: &Inst<M::Op>) -> Option<VReg>
    requires { Ranged vs.now }
{
    match *inst {
        Inst::Move { dst, .. } | Inst::Havoc { dst } => virtual_of(vs, dst),
        Inst::Op { op } => match M::constant(op) {
            Some(constant) => virtual_of(vs, Loc::Gpr { reg: constant.dst }),
            None => None,
        },
        Inst::Nop | Inst::Call { .. } | Inst::Address { .. } => None,
    }
}

impl Edges {
    fn usage(&mut self, v: VReg) -> &mut Usage {
        &mut self.usages[v.id as usize % MAX_VREGS]
    }

    fn is_written_in(&self, v: VReg, block: Label) -> bool {
        same(
            self.usages[v.id as usize % MAX_VREGS].written_in,
            Some(block),
        )
    }

    fn forget_writes(&mut self, vs: &VRegs)
        requires { Ranged vs.now }
    {
        for id in 0..vs.count as usize {
            self.usages[id].written_in = None;
        }
    }

    fn note_read(&mut self, v: VReg, block: Label) {
        let is_exposed = !self.is_written_in(v, block);
        let usage = self.usage(v);
        usage.readers = match usage.readers {
            Readers::None if is_exposed => Readers::One { block },
            _ => Readers::Many,
        };
    }

    fn note_writes(&mut self, names: &Names, span: Span, block: Label) {
        for k in span.reads as u32..span.all() {
            self.usage(names.at(span, k)).written_in = Some(block);
        }
    }

    /// Where the block leads, if it is empty and one edge enters it.
    fn passes_to<M: Machine>(&self, f: &FuncOf<M>, block: Label) -> Option<Label> {
        let found = rows::block(f, row(block));
        match found.term {
            Term::Jmp { to } if found.insts.len == 0 && self.npreds[row(block)] == 1 => Some(to),
            _ => None,
        }
    }

    /// How many edges lead from block `b` to `join`, at once or through a block of their own. A
    /// table's edges are too many to search and count as none, so nothing moves for their blocks.
    fn edges_to<M: Machine>(&self, f: &FuncOf<M>, b: usize, join: Label) -> u32
        requires { Shaped f.now × (b < f.now.nblocks) }
    {
        let term = &rows::block(f, b).term;
        if let Term::Table { .. } = *term {
            return 0;
        }
        let mut count = 0;
        for k in 0..regs::edges(term) {
            let to = regs::edge(f, term, k);
            if to.id == join.id || same(self.passes_to::<M>(f, to), Some(join)) {
                count += 1;
            }
        }
        count
    }

    /// The block on the edge from block `b` to `join`, where that is the one way.
    fn edge_block<M: Machine>(&self, f: &FuncOf<M>, b: usize, join: Label) -> Option<Label>
        requires { Shaped f.now × (b < f.now.nblocks) }
    {
        if self.edges_to::<M>(f, b, join) != 1 {
            return None;
        }
        let term = &rows::block(f, b).term;
        for k in 0..regs::edges(term) {
            let to = regs::edge(f, term, k);
            if to.id != join.id && same(self.passes_to::<M>(f, to), Some(join)) {
                return Some(to);
            }
        }
        None
    }

    fn clear<M: Machine>(&mut self, f: &FuncOf<M>, vs: &VRegs)
        requires { Shaped f.now × Ranged vs.now }
    {
        for id in 0..vs.count as usize {
            self.usages[id] = UNUSED;
        }
        for k in 0..f.ninsts {
            self.sunk[k] = None;
        }
        for b in 0..f.nblocks {
            self.npreds[b] = 0;
            self.takes[b] = false;
        }
    }

    fn read_block<M: Machine>(
        &mut self,
        f: &FuncOf<M>,
        sigs: &Signatures,
        vs: &VRegs,
        names: &Names,
        b: usize,
        locs: &mut Locs,
    )
        requires { Shaped f.now × Calls sigs.now f.now × Ranged vs.now × (b < f.now.nblocks) }
    {
        let block = rows::block(f, b);
        let label = Label { id: b as u32 };
        for k in block.insts.first..block.insts.first + block.insts.len {
            let span = names.span(k);
            for n in 0..span.reads as u32 {
                self.note_read(names.at(span, n), label);
            }
            self.note_writes(names, span, label);
        }
        regs::term_reads::<M>(sigs, f, &block.term, locs);
        for k in 0..locs.len {
            if let Some(v) = virtual_of(vs, locs.locs[k]) {
                self.note_read(v, label);
            }
        }
        for k in 0..regs::edges(&block.term) {
            let to = row(regs::edge(f, &block.term, k));
            self.npreds[to] = self.npreds[to].saturating_add(1);
        }
    }

    /// Counts the block's edges for each register that it writes for another block to read.
    fn feed<M: Machine>(&mut self, f: &FuncOf<M>, vs: &VRegs, b: usize)
        requires { Shaped f.now × Ranged vs.now × (b < f.now.nblocks) }
    {
        let insts = rows::block(f, b).insts;
        let label = Label { id: b as u32 };
        for k in insts.first..insts.first + insts.len {
            let Some(v) = plainly_written::<M>(vs, rows::inst(f, k as usize)) else {
                continue;
            };
            if self.is_written_in(v, label) {
                continue;
            }
            if let Readers::One { block } = self.usage(v).readers {
                let edges = self.edges_to::<M>(f, b, block);
                let usage = self.usage(v);
                usage.written_in = Some(label);
                usage.fed = usage.fed.saturating_add(edges);
            }
        }
    }

    /// Whether what the instruction copies is still there at the end of the block.
    fn keeps_source<O>(&self, vs: &VRegs, inst: &Inst<O>, block: Label) -> bool
        requires { Ranged vs.now }
    {
        match *inst {
            Inst::Move { src, .. } => match virtual_of(vs, src) {
                Some(v) => !self.is_written_in(v, block),
                None => false,
            },
            Inst::Op { .. } => true,
            Inst::Nop | Inst::Call { .. } | Inst::Havoc { .. } | Inst::Address { .. } => false,
        }
    }

    /// Where an instruction of block `b` may go. A register is live on the edges into the block
    /// that reads it and nowhere else, if it is written just before each of them.
    fn place<M: Machine>(
        &mut self,
        f: &FuncOf<M>,
        vs: &VRegs,
        inst: &Inst<M::Op>,
        b: usize,
    ) -> Option<Label>
        requires { Shaped f.now × Ranged vs.now × (b < f.now.nblocks) }
    {
        let label = Label { id: b as u32 };
        let v = plainly_written::<M>(vs, inst)?;
        let usage = *self.usage(v);
        let Readers::One { block } = usage.readers else {
            return None;
        };
        if self.is_written_in(v, label)
            || usage.fed != self.npreds[row(block)]
            || !self.keeps_source(vs, inst, label)
        {
            return None;
        }
        self.edge_block::<M>(f, b, block)
    }

    /// Walks back from the end of the block to its last call. Returns whether anything moves.
    fn plan_block<M: Machine>(&mut self, f: &FuncOf<M>, vs: &VRegs, names: &Names, b: usize) -> bool
        requires { Shaped f.now × Ranged vs.now × (b < f.now.nblocks) }
    {
        let block = rows::block(f, b);
        if regs::edges(&block.term) < 2 {
            return false;
        }
        let mut any = false;
        let mut k = block.insts.first + block.insts.len;
        while k > block.insts.first {
            k -= 1;
            let inst = rows::inst(f, k as usize);
            if let Inst::Call { .. } = *inst {
                break;
            }
            if let Some(to) = self.place::<M>(f, vs, inst, b) {
                self.sunk[k as usize] = Some(to);
                self.takes[row(to)] = true;
                any = true;
            }
            self.note_writes(names, names.span(k), Label { id: b as u32 });
        }
        any
    }

    fn plan<M: Machine>(
        &mut self,
        f: &FuncOf<M>,
        sigs: &Signatures,
        vs: &VRegs,
        names: &Names,
    ) -> bool
        requires { Shaped f.now × Calls sigs.now f.now × Ranged vs.now }
    {
        let mut locs = Locs::new();
        self.clear::<M>(f, vs);
        for b in 0..f.nblocks {
            self.read_block::<M>(f, sigs, vs, names, b, &mut locs);
        }
        self.forget_writes(vs);
        for b in 0..f.nblocks {
            self.feed::<M>(f, vs, b);
        }
        self.forget_writes(vs);
        let mut any = false;
        for b in 0..f.nblocks {
            any |= self.plan_block::<M>(f, vs, names, b) || passed::has_any::<M>(f, sigs, names, b);
        }
        any
    }

    /// Copies the instructions of block `from` that go to `to`, or for `None` those that stay.
    fn copy<M: Machine>(
        &self,
        f: &FuncOf<M>,
        sigs: &Signatures,
        vs: &VRegs,
        names: &Names,
        from: usize,
        to: Option<Label>,
        out: &mut FuncOf<M>,
    )
        requires {
            Shaped f.now
            × (from < f.now.nblocks)
            × Sized out.old
            × Ranged vs.now
            × Calls sigs.now f.now
        }
        ensures { Sized out.new × Grew out.old out.new }
    {
        let insts = rows::block(f, from).insts;
        for k in insts.first..insts.first + insts.len {
            if same(self.sunk[k as usize], to) {
                build::push(out, *rows::inst(f, k as usize));
                passed::move_back::<M>(f, sigs, vs, names, from, k, out);
            }
        }
    }

    fn write_block<M: Machine>(
        &self,
        f: &FuncOf<M>,
        sigs: &Signatures,
        order: &Order,
        vs: &VRegs,
        names: &Names,
        b: usize,
        out: &mut FuncOf<M>,
    )
        requires {
            Shaped f.now
            × (b < f.now.nblocks)
            × Sized out.old
            × Ranged vs.now
            × Calls sigs.now f.now
        }
        ensures { Sized out.new }
    {
        let block = rows::block(f, b);
        let label = Label { id: b as u32 };
        build::start(out, label);
        if let Link::To { row } = order.preds[b] {
            let above = order.edges[row as usize % EDGES].from as usize;
            if self.takes[b] && above < f.nblocks {
                self.copy::<M>(f, sigs, vs, names, above, Some(label), out);
            }
        }
        self.copy::<M>(f, sigs, vs, names, b, None, out);
        build::end(out, label, block.term, block.depth);
    }

    /// Writes the function to `out`, unless nothing moves. Returns whether it did.
    pub fn sink<M: Machine>(
        &mut self,
        f: &FuncOf<M>,
        sigs: &Signatures,
        order: &Order,
        vs: &VRegs,
        names: &Names,
        out: &mut FuncOf<M>,
    ) -> bool
        requires { Shaped f.now × Calls sigs.now f.now × Ranged vs.now × Sized out.old }
        ensures { Sized out.new }
    {
        if !self.plan::<M>(f, sigs, vs, names) {
            return false;
        }
        build::clear::<M>(out, f.id, f.nblocks);
        out.outgoing = f.outgoing;
        out.area = f.area;
        out.nregs = f.nregs;
        out.nxmms = f.nxmms;
        for k in 0..f.ncases {
            build::push_case(out, f.cases[k]);
        }
        for b in 0..f.nblocks {
            self.write_block::<M>(f, sigs, order, vs, names, b, out);
        }
        !out.full
    }
}
