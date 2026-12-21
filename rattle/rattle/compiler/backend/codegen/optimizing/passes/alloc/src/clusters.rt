// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A cluster is a run of accesses to a spilled bundle that lie close together in one block, with no
//! call among them. It asks for a register of its own, which is loaded before its first read and
//! stored after its last write.

ghost { from Rattle.register_alloc.specs.Input use Numbered, Shaped };
ghost { from Rattle.register_alloc.specs.Ranges use IsRow, Ranged };
ghost {
  from Rattle.register_alloc.specs.TheConstants use
    order-INDICES as INDICES, vregs-MAX_VREGS as MAX_VREGS
};

use crate::names::Names;
use crate::operands::Operands;
use crate::order::{Link, Order};
use crate::splitter::Splitter;
use crate::vregs::{Assignment, ID_BITS, Kind, MAX_VREGS, VReg, VRegs};
use crate::{assign, operands};
use ids::{ENTRY, Label, Signatures};
use low_func::target::{FuncOf, Machine};
use low_func::{regs, rows};
use support::sort;
use wide_low::{Inst, Loc};

pub const CLUSTERS: usize = wide_limits::CLUSTERS;

/// The most instructions from one access of a cluster to the next. Over a longer gap the register
/// serves nothing, and a bundle has more use for it.
const MAX_GAP: u32 = 32;

/// A cluster takes no more accesses once it has this many, which bounds the count.
const MAX_ACCESSES: u32 = 1 << 16;

#[derive(Clone, Copy)]
pub struct Cluster {
    pub bundle: VReg,
    /// The indices of its first and last instructions, and of the last that writes.
    pub first: u32,
    pub last: u32,
    pub last_write: u32,
    /// Whether its first access reads.
    pub loads: bool,
    /// Whether its last write must reach the slot.
    pub stores: bool,
    /// The reads and writes of memory that the bundle would take without the cluster.
    pub accesses: u32,
    pub block: Label,
    pub assigned: Assignment,
}

pub const NONE: Cluster = Cluster {
    bundle: VReg { id: 0 },
    first: 0,
    last: 0,
    last_write: 0,
    loads: false,
    stores: false,
    accesses: 0,
    block: ENTRY,
    assigned: Assignment::Spilled,
};

#[derive(Drop)]
pub struct Clusters {
    /// In the order of their first instructions.
    pub rows: [Cluster; CLUSTERS],
    pub len: usize,
    /// As in `assign::Queue`, for the clusters that save an access.
    pub keys: [u64; CLUSTERS],
    pub nkeys: usize,
    /// The last cluster of each bundle, and the first of its ranges that is not behind the walk.
    pub lasts: [Link; MAX_VREGS],
    pub ranges: [Link; MAX_VREGS],
    /// The index of the last call or start of a block, then the block.
    pub fence: u32,
    pub block: Label,
}

impl Clusters {
    pub fn clear(&mut self) {
        self.len = 0;
        self.nkeys = 0;
    }

    /// Whether the bundle is live after the instruction at this index. The walk asks in order.
    fn is_live_after(&mut self, vs: &VRegs, b: VReg, index: u32) -> bool
        requires { Ranged vs.now × (b.id < vs.now.count) × (index < INDICES) }
    {
        let point = 2 * index + 2;
        let mut left = vs.nranges;
        while let Link::To { row } = self.ranges[b.id as usize] {
            if left == 0 || row as usize >= vs.nranges {
                return true;
            }
            left -= 1;
            let range = vs.ranges[row as usize];
            if range.end > point {
                return range.start < point;
            }
            self.ranges[b.id as usize] = range.next;
        }
        false
    }

    /// Starts a cluster, and returns its row. With the table full, the access uses the slot.
    fn open(&mut self, b: VReg, index: u32, reads: bool) -> Option<usize>
        requires { b.id < MAX_VREGS }
        ensures { IsRow result }
    {
        let row = self.len;
        if row >= CLUSTERS {
            return None;
        }
        let mut cluster = NONE;
        cluster.bundle = b;
        cluster.first = index;
        cluster.loads = reads;
        cluster.block = self.block;
        self.rows[row] = cluster;
        self.lasts[b.id as usize] = Link::To { row: row as u32 };
        self.len += 1;
        Some(row)
    }

    /// The row of the cluster that an access at this index goes on, a new one if none is near.
    fn row_for(&mut self, b: VReg, index: u32, reads: bool) -> Option<usize>
        requires { b.id < MAX_VREGS }
        ensures { IsRow result }
    {
        if let Link::To { row } = self.lasts[b.id as usize] {
            if (row as usize) < CLUSTERS {
                let last = &self.rows[row as usize];
                let is_near = index <= MAX_GAP || index - MAX_GAP <= last.last;
                if last.first >= self.fence && is_near && last.accesses < MAX_ACCESSES {
                    return Some(row as usize);
                }
            }
        }
        self.open(b, index, reads)
    }

    fn access(&mut self, vs: &VRegs, b: VReg, index: u32, reads: bool, writes: bool)
        requires { Ranged vs.now × (b.id < vs.now.count) × (index < INDICES) }
    {
        let Assignment::Slot { .. } = vs.assigned[b.id as usize] else {
            return;
        };
        let Some(row) = self.row_for(b, index, reads) else {
            return;
        };
        let mut cluster = self.rows[row];
        cluster.last = index;
        if cluster.accesses < MAX_ACCESSES {
            cluster.accesses += reads as u32 + writes as u32;
        }
        if writes {
            cluster.last_write = index;
        }
        // A value that dies in the cluster needs no store, and nor does a constant.
        let is_kept = self.is_live_after(vs, b, index) && !vs.is_constant(b);
        cluster.stores = (cluster.stores || writes) && is_kept;
        self.rows[row] = cluster;
    }

    fn access_loc(&mut self, vs: &VRegs, loc: Loc, index: u32, writes: bool)
        requires { Ranged vs.now × (index < INDICES) }
    {
        if let Kind::Virtual { vreg } = vs.bundle_of(loc) {
            self.access(vs, vreg, index, !writes, writes);
        }
    }

    fn inst<M: Machine>(
        &mut self,
        sigs: &Signatures,
        vs: &VRegs,
        names: &Names,
        inst: &Inst<M::Op>,
        nth: u32,
        index: u32,
    )
        requires { Ranged vs.now × (index < INDICES) }
    {
        match *inst {
            Inst::Nop => {}
            Inst::Call { .. } => {
                if regs::clobbers(sigs, inst) {
                    self.fence = index;
                }
            }
            Inst::Havoc { dst } => self.access_loc(vs, dst, index, true),
            Inst::Address { dst, .. } => self.access_loc(vs, Loc::Gpr { reg: dst }, index, true),
            Inst::Move { dst, src } => {
                if !vs.are_bundled(dst, src) {
                    self.access_loc(vs, src, index, false);
                    self.access_loc(vs, dst, index, true);
                }
            }
            Inst::Op { op } => {
                let mut os = Operands::new();
                operands::of_op(vs, names, nth, M::fold(op), &mut os);
                for k in 0..os.len {
                    let row = os.rows[k];
                    self.access(vs, row.bundle, index, row.reads, row.writes);
                }
            }
        }
    }

    /// Queues the clusters that save an access. A bundle needs none where a split holds it in a
    /// register.
    pub fn queue(&mut self, splitter: &Splitter) {
        self.nkeys = 0;
        let count = if self.len < CLUSTERS {
            self.len
        } else {
            CLUSTERS
        };
        for row in 0..count {
            let c = self.rows[row];
            let own = c.loads as u32 + c.stores as u32;
            if c.accesses > own && c.first <= c.last && !splitter.holds(c.bundle, c.block) {
                let saved = (c.accesses - own) as u64 * splitter.regions.frequency(c.block);
                let length = 2 * (c.last - c.first) as u64 + 2;
                self.keys[self.nkeys] = assign::density(saved, length) << ID_BITS | row as u64;
                self.nkeys += 1;
            }
        }
        sort::sort(&mut self.keys[..self.nkeys]);
    }

    /// Finds the clusters of the bundles that have a slot.
    pub fn fill<M: Machine>(
        &mut self,
        f: &FuncOf<M>,
        sigs: &Signatures,
        order: &Order,
        vs: &VRegs,
        names: &Names,
    )
        requires { Shaped f.now × Numbered f.now order.now × Ranged vs.now }
    {
        self.clear();
        for id in 0..vs.count as usize {
            self.lasts[id] = Link::End;
            self.ranges[id] = vs.firsts[id];
        }
        for b in 0..f.nblocks {
            let block = rows::block(f, b);
            self.fence = order.starts[b];
            self.block = Label { id: b as u32 };
            for k in 0..block.insts.len {
                let index = order.starts[b] + k;
                if !order.dead[index as usize] {
                    let nth = block.insts.first + k;
                    self.inst::<M>(sigs, vs, names, rows::inst(f, nth as usize), nth, index);
                }
            }
        }
    }
}
