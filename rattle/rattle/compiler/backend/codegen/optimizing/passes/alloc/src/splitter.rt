// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Splits a bundle that finds no register for its whole length, or only one that must first be
//! saved. It gets one register for the regions where that is free and pays, and its slot for the
//! others. For each register, one pass up the tree of regions gives the least cost.

mod hints;

ghost { from Rattle.register_alloc.specs.Input use Calls, Numbered, Shaped };
ghost { from Rattle.register_alloc.specs.Ranges use Ranged };
ghost { from Rattle.register_alloc.specs.TheConstants use vregs-MAX_VREGS as MAX_VREGS };
ghost { from Rattle.wide_low.specs.TheConstants use BLOCKS };

use crate::accesses::{ACCESSES, Accesses};
use crate::graph::{Graph, point, row};
use crate::names::Names;
use crate::occupancy::{GROUP, Occupancy};
use crate::order::{Link, Order};
use crate::prices::{Cost, Prices, Row};
use crate::regions::{ENTRY_FREQUENCY, OUTERMOST, Region, Regions};
use crate::splits::{Splits, When};
use crate::vregs::{VReg, VRegs};
use hints::Wishes;
use ids::{ENTRY, Label, Signatures};
use low_func::target::{FuncOf, Machine};
use support::sort;
use wide_low::BLOCKS;

/// A bundle cut into more pieces than this stays whole.
const PIECES: usize = 2 * BLOCKS;

/// The rows that the searches of one round may visit. The largest functions of the compiler itself
/// stay far below this. A search that starts after it is spent finds no split.
const MAX_WORK: u64 = 1 << 26;

/// Where one region in this many is touched, reading them all costs less than sorting those.
const DENSE: usize = 8;

/// The cost of what cannot be.
pub const NEVER: u64 = u64::MAX;

/// What is known of the bundle in hand in one region.
#[derive(Clone, Copy)]
pub struct Tally {
    /// The turn of the search for which the row was filled.
    pub turn: u32,
    /// The registers in use somewhere the bundle is live.
    pub busy: u64,
    /// The cost of its accesses in memory, and of a store after each write.
    pub uses: u64,
    pub writes: u64,
    /// The frequency of the ways in and of the ways out on which it is live, and of the ways out of
    /// regions below that end in this one.
    pub ins: u64,
    pub outs: u64,
    pub landings: u64,
    pub is_written_below: bool,
    /// The least cost of the region and those below it, in the register and in the slot.
    pub held: u64,
    pub spilled: u64,
    pub is_held: bool,
    /// The slot is current throughout.
    pub is_clean: bool,
}

const BLANK: Tally = Tally {
    turn: 0,
    busy: 0,
    uses: 0,
    writes: 0,
    ins: 0,
    outs: 0,
    landings: 0,
    is_written_below: false,
    held: 0,
    spilled: 0,
    is_held: false,
    is_clean: false,
};

impl Tally {
    fn cost(&self) -> Cost {
        Cost {
            held: self.held,
            spilled: self.spilled,
        }
    }
}

/// What the search reads of a block for each piece.
#[derive(Clone, Copy)]
pub struct Site {
    pub start: u32,
    pub end: u32,
    pub region: Region,
    pub succs: u32,
    pub frequency: u64,
    pub opens_at_start: bool,
    /// Each way out of the block stays in its region, so that no bundle changes places at its end.
    pub is_inner: bool,
}

/// The part of a live range that lies in one block.
#[derive(Clone, Copy)]
pub struct Piece {
    pub block: Label,
    pub start: u32,
    pub end: u32,
}

#[derive(Clone, Copy)]
struct Choice {
    bit: u32,
    /// Whether each write is stored at once.
    through: bool,
}

impl Choice {
    /// The register as a set of one.
    fn set(self) -> u64 {
        1 << (self.bit % 64)
    }
}

#[derive(Drop)]
struct Best {
    choice: Option<Choice>,
    cost: u64,
}

/// What a split may take. It costs less than `limit`.
#[derive(Clone, Copy)]
pub struct Wanted {
    pub candidates: u64,
    pub limit: u64,
}

#[derive(Drop)]
pub struct Splitter {
    pub graph: Graph,
    pub regions: Regions,
    pub accesses: Accesses,
    pub splits: Splits,
    pub sites: [Site; BLOCKS],
    /// Where the blocks start.
    pub starts: [u32; BLOCKS],
    /// Counts the bundles tried, so that no table is cleared between them.
    pub turn: u32,
    /// The rows that the searches of this round may still visit.
    pub work: u64,
    pub tallies: [Tally; BLOCKS],
    /// The rows of the regions that have a tally for this turn, as keys to sort.
    pub touched: [u64; BLOCKS],
    pub ntouched: usize,
    /// The regions where the bundle is live and those above them, children first.
    pub listed: [Region; BLOCKS],
    pub nlisted: usize,
    /// The place of each region in the list.
    pub nths: [u32; BLOCKS],
    pub prices: Prices,
    pub pieces: [Piece; PIECES],
    pub npieces: usize,
    /// The last turn whose bundle is live into the block.
    pub live_in: [u32; BLOCKS],
    pub wishes: Wishes,
}

impl Splitter {
    /// Leaves one region and no split.
    pub fn clear(&mut self, nblocks: usize, nvregs: u32)
        requires { (nblocks ≤ BLOCKS) × (nvregs ≤ MAX_VREGS) }
    {
        self.turn = 0;
        for b in 0..nblocks {
            self.tallies[b].turn = 0;
            self.live_in[b] = 0;
        }
        self.regions.clear(nblocks);
        self.next_round(nblocks, nvregs);
    }

    /// Leaves no split, and the work of a whole round.
    pub fn next_round(&mut self, nblocks: usize, nvregs: u32)
        requires { (nblocks ≤ BLOCKS) × (nvregs ≤ MAX_VREGS) }
    {
        self.work = MAX_WORK;
        self.splits.clear(nblocks, nvregs);
    }

    /// Finds the frequencies and the regions. Where splits are not wanted one region stays, so none
    /// is found.
    pub fn survey<M: Machine>(
        &mut self,
        f: &FuncOf<M>,
        sigs: &Signatures,
        order: &Order,
        is_wanted: bool,
        counts: &[u8],
    )
        requires { Shaped f.now × Numbered f.now order.now }
    {
        self.graph.fill::<M>(f, sigs, order);
        self.regions.fill(&self.graph, is_wanted);
        self.regions.take_counts(&self.graph, counts, f.nblocks);
        for b in 0..f.nblocks {
            self.sites[b] = self.site_of(Label { id: b as u32 });
            self.starts[b] = self.sites[b].start;
        }
    }

    fn site_of(&self, block: Label) -> Site {
        let node = self.graph.node(block);
        let place = self.regions.place(block);
        let mut is_inner = true;
        for k in 0..node.succs.len {
            let there = self.regions.on_arrival(self.graph.succ(block, k));
            is_inner = is_inner && there.row == place.region.row;
        }
        Site {
            start: node.start,
            end: node.end,
            region: place.region,
            succs: node.succs.len,
            frequency: place.frequency,
            opens_at_start: place.opens_at_start(),
            is_inner,
        }
    }

    fn site(&self, block: Label) -> &Site {
        &self.sites[row(block)]
    }

    /// Lists the accesses and the wishes, once the bundles are made.
    pub fn fill<M: Machine>(
        &mut self,
        f: &FuncOf<M>,
        sigs: &Signatures,
        order: &Order,
        vs: &VRegs,
        names: &Names,
    )
        requires { Shaped f.now × Calls sigs.now f.now × Numbered f.now order.now × Ranged vs.now }
    {
        self.wishes.fill(f, &self.regions, vs);
        if self.regions.len > 1 {
            self.accesses.fill::<M>(f, sigs, order, vs, names);
        }
    }

    /// The nth region of the list.
    fn listed(&self, nth: usize) -> Region {
        self.listed[nth % BLOCKS]
    }

    /// The nth region that was touched.
    fn touched(&self, nth: usize) -> Region {
        let key = self.touched[nth % BLOCKS] % BLOCKS as u64;
        Region { row: key as u32 }
    }

    fn spend(&mut self, rows: u64) {
        self.work = self.work.saturating_sub(rows);
    }

    fn piece(&self, nth: usize) -> Piece {
        self.pieces[nth % PIECES]
    }

    /// Whether the bundle is in its register in the block.
    pub fn holds(&self, b: VReg, block: Label) -> bool {
        self.splits.holds(b, self.regions.place(block).region)
    }

    /// What a save and a restore cost for a register that the bundle is the first to use. They may
    /// come as late as the bundle starts, so they cost less where that block is rare.
    pub fn save_cost(&self, vs: &VRegs, b: VReg) -> u64
        requires { Ranged vs.now × (b.id < vs.now.count) }
    {
        let Link::To { row } = vs.firsts[b.id as usize] else {
            return 0;
        };
        let block = self.block_at(ENTRY, vs.ranges[row as usize].start);
        self.regions.place(block).frequency.min(ENTRY_FREQUENCY) + ENTRY_FREQUENCY / 2
    }

    /// Gives the region a row for this turn, if it has none.
    fn touch(&mut self, region: Region) {
        let t = &mut self.tallies[region.at()];
        if t.turn != self.turn {
            *t = BLANK;
            t.turn = self.turn;
            if self.ntouched < BLOCKS {
                self.touched[self.ntouched] = region.row as u64;
                self.ntouched += 1;
            }
        }
    }

    /// The region's row for this turn.
    fn tally(&mut self, region: Region) -> &mut Tally {
        self.touch(region);
        &mut self.tallies[region.at()]
    }

    fn is_live_in(&self, block: Label) -> bool {
        self.live_in[row(block)] == self.turn
    }

    /// Cuts `start .. end` at the ends of blocks, from the block of `start` on. Returns the last
    /// block, or nothing where the table has no room.
    fn cut_range(&mut self, first: Label, start: u32, end: u32) -> Option<Label> {
        let mut block = first;
        let mut from = start;
        while from < end {
            let site = self.site(block);
            let to = if end < site.end { end } else { site.end };
            if self.npieces >= PIECES || to <= from {
                return None;
            }
            if from == site.start {
                self.live_in[row(block)] = self.turn;
            }
            self.pieces[self.npieces] = Piece {
                block,
                start: from,
                end: to,
            };
            self.npieces += 1;
            self.spend(1);
            from = to;
            if from < end {
                block = Label {
                    id: row(block) as u32 + 1,
                };
            }
        }
        Some(block)
    }

    /// The block of the point, which is not before block `from` and is often near it.
    fn block_at(&self, from: Label, point: u32) -> Label {
        let end = self.graph.len.min(BLOCKS);
        let mut low = row(from);
        let mut step = 1;
        while low + step < end && self.starts[low + step] <= point {
            low += step;
            step *= 2;
        }
        let mut high = end.min(low + step);
        while low + 1 < high {
            let middle = (low + high) / 2;
            if self.starts[middle] <= point {
                low = middle;
            } else {
                high = middle;
            }
        }
        Label { id: low as u32 }
    }

    fn cut(&mut self, vs: &VRegs, b: VReg) -> bool
        requires { Ranged vs.now × (b.id < vs.now.count) }
    {
        self.npieces = 0;
        let mut block = ENTRY;
        let mut w = vs.ranges(b);
        while let Some(range) = vs.next(&mut w) {
            let first = self.block_at(block, range.start);
            let Some(last) = self.cut_range(first, range.start, range.end) else {
                return false;
            };
            block = last;
        }
        true
    }

    /// `busy` are the registers in use at the block's terminator, before which a load would stand.
    fn tally_edges(&mut self, block: Label, busy: u64) {
        let place = *self.site(block);
        let mut outermost = place.region;
        for k in 0..place.succs {
            let to = self.graph.succ(block, k);
            let there = self.regions.on_arrival(to);
            if self.is_live_in(to) && there.row != place.region.row {
                let t = self.tally(there);
                t.busy |= busy;
                if there.row > place.region.row {
                    t.ins = t.ins.saturating_add(place.frequency);
                } else if there.row < outermost.row {
                    outermost = there;
                }
            }
        }
        if outermost.row < place.region.row {
            let t = self.tally(place.region);
            t.outs = t.outs.saturating_add(place.frequency);
            let t = self.tally(outermost);
            t.landings = t.landings.saturating_add(place.frequency);
        }
    }

    fn tally_piece(&mut self, piece: Piece, taken: &Occupancy) {
        let site = *self.site(piece.block);
        self.spend((piece.end.saturating_sub(piece.start) / GROUP) as u64);
        let t = self.tally(site.region);
        t.busy |= taken.within(piece.start, point(piece.end));
        if piece.start == site.start && site.opens_at_start {
            t.ins = t.ins.saturating_add(site.frequency);
        }
        if piece.end == site.end {
            self.spend(site.succs as u64);
            if !site.is_inner {
                let busy = taken.within(site.end.saturating_sub(2), point(site.end));
                self.tally_edges(piece.block, busy);
            }
        }
    }

    /// Returns the cost of the slot alone, and the registers that are free in some region where the
    /// bundle is accessed.
    fn tally_accesses(&mut self, b: VReg) -> (u64, u64)
        requires { b.id < MAX_VREGS }
    {
        let mut alone = 0u64;
        let mut useful = 0;
        // It costs as much as a write to make the two places agree at the entry.
        if self.is_live_in(ENTRY) {
            let frequency = self.site(ENTRY).frequency;
            self.tally(OUTERMOST).writes = frequency;
        }
        let mut at = self.accesses.last(b);
        let mut left = ACCESSES;
        while let Link::To { row } = at {
            if left == 0 {
                break;
            }
            left -= 1;
            self.spend(1);
            let access = self.accesses.at(row);
            at = access.earlier;
            let place = *self.site(access.block);
            let read = if access.reads { place.frequency } else { 0 };
            let written = if access.writes { place.frequency } else { 0 };
            let stored = if access.computes { written } else { 0 };
            let t = self.tally(place.region);
            t.uses = t.uses.saturating_add(read).saturating_add(stored);
            t.writes = t.writes.saturating_add(written);
            t.is_written_below |= access.writes;
            useful |= !t.busy;
            alone = alone.saturating_add(read).saturating_add(stored);
        }
        (alone, useful)
    }

    /// Hands up to the parent what the region and those below it hold.
    fn list(&mut self, region: Region) {
        if self.nlisted >= BLOCKS {
            return;
        }
        self.listed[self.nlisted] = region;
        self.nths[region.at()] = self.nlisted as u32;
        self.nlisted += 1;
        let t = self.tally(region);
        t.outs = t.outs.saturating_sub(t.landings);
        let below = *t;
        let parent = self.regions.parent(region);
        let up = self.tally(parent);
        up.is_written_below |= below.is_written_below;
        up.outs = up.outs.saturating_add(below.outs);
    }

    /// Lists the regions that were touched and those above them, from the highest row down, so
    /// that each comes before its parent.
    fn list_all(&mut self) {
        let mut k = 0;
        while k < self.ntouched && k < BLOCKS {
            let region = self.touched(k);
            let parent = self.regions.parent(region);
            self.touch(parent);
            k += 1;
        }
        let len = self.ntouched.min(BLOCKS);
        self.spend(len as u64);
        self.nlisted = 0;
        if len * DENSE >= self.regions.len as usize {
            self.list_by_rows();
        } else {
            self.list_by_keys(len);
        }
        self.prices.clear();
        for k in 0..self.nlisted.min(BLOCKS) {
            let row = self.row_of(self.listed(k));
            self.prices.push(row);
        }
    }

    fn list_by_keys(&mut self, len: usize)
        requires { len ≤ BLOCKS }
    {
        sort::sort(&mut self.touched[..len]);
        let mut k = len;
        while k > 0 {
            k -= 1;
            self.list(self.touched(k));
        }
    }

    fn list_by_rows(&mut self) {
        let mut row = (self.regions.len as usize).min(BLOCKS);
        while row > 0 {
            row -= 1;
            if self.tallies[row].turn == self.turn {
                self.list(Region { row: row as u32 });
            }
        }
    }

    /// What the prices read of a region that is listed.
    fn row_of(&self, region: Region) -> Row {
        let up = self.nths[self.regions.parent(region).at()];
        let t = &self.tallies[region.at()];
        Row::new(
            up,
            t.is_written_below,
            t.busy,
            t.uses,
            t.writes,
            t.ins,
            t.outs,
        )
    }

    /// Tries the register, without a store after each write first.
    fn try_register(&mut self, bit: u32, best: &mut Best) {
        let (late, through) = self.prices.price(1 << (bit % 64));
        if late < best.cost {
            best.choice = Some(Choice {
                bit,
                through: false,
            });
            best.cost = late;
        }
        if through < best.cost {
            best.choice = Some(Choice { bit, through: true });
            best.cost = through;
        }
    }

    /// Registers in use in the same regions have the same prices, so only the first is tried.
    fn try_all(&mut self, candidates: u64, best: &mut Best) {
        let mut rest = candidates;
        while rest != 0 {
            let bit = u64::trailing_zeros(rest) % 64;
            rest &= rest - 1;
            let (floor, alike) = self.prices.floor(1 << bit, rest);
            rest &= !alike;
            self.spend(self.nlisted as u64);
            if floor < best.cost {
                self.try_register(bit, best);
                self.spend((self.nlisted as u64).saturating_mul(2));
            }
        }
    }

    /// Writes the costs of the choice to the tallies. The last region listed is region 0.
    fn price_choice(&mut self, choice: Choice) {
        self.spend(self.nlisted as u64);
        self.prices.keep(choice.set(), choice.through);
        for k in 0..self.nlisted {
            let cost = self.prices.row(k).cost(choice.set(), choice.through);
            let t = &mut self.tallies[self.listed(k).at()];
            t.held = cost.held;
            t.spilled = cost.spilled;
        }
    }

    /// Reads the places off the prices, parents first.
    fn settle(&mut self, through: bool) {
        let top = &mut self.tallies[0];
        top.is_held = top.held < top.spilled;
        top.is_clean = through || !top.is_held;
        let mut k = self.nlisted;
        while k > 1 {
            k -= 1;
            let region = self.listed(k - 1);
            let up = self.tallies[self.regions.parent(region).at()];
            let row = *self.prices.row(k - 1);
            let t = &mut self.tallies[region.at()];
            let cost = t.cost();
            t.is_held = if up.is_held {
                t.held <= row.if_spilled(cost, through)
            } else {
                row.if_held(cost, through) < t.spilled
            };
            t.is_clean = through || (!t.is_written_below && (up.is_clean || !up.is_held));
        }
    }

    /// Returns whether the bundle is loaded at the end of the block.
    fn shift_at_end(&mut self, block: Label, b: VReg) -> bool {
        let here = self.tallies[self.site(block).region.at()];
        let mut wants_register = false;
        let mut wants_slot = false;
        for k in 0..self.graph.node(block).succs.len {
            let to = self.graph.succ(block, k);
            if self.is_live_in(to) {
                let there = &self.tallies[self.regions.on_arrival(to).at()];
                wants_register |= there.is_held;
                wants_slot |= !there.is_held || there.is_clean;
            }
        }
        if here.is_held && !here.is_clean && wants_slot {
            self.splits.shift(block, b, When::StoreAtEnd);
        }
        let loads = !here.is_held && wants_register;
        if loads {
            self.splits.shift(block, b, When::LoadAtEnd);
        }
        loads
    }

    fn shift_at_start(&mut self, block: Label, b: VReg) {
        let region = self.site(block).region;
        let here = self.tallies[region.at()];
        let up = self.tallies[self.regions.parent(region).at()];
        if here.is_held && !up.is_held {
            self.splits.shift(block, b, When::LoadAtStart);
        } else if up.is_held && !here.is_held && !up.is_clean {
            self.splits.shift(block, b, When::StoreAtStart);
        }
    }

    /// A bundle that is live at the entry is not set yet, so its register and its slot may differ.
    fn shift_at_entry(&mut self, b: VReg, is_constant: bool) {
        let top = &self.tallies[0];
        if self.is_live_in(ENTRY) && top.is_held && (top.is_clean || is_constant) {
            self.splits.shift(ENTRY, b, When::LoadAtStart);
        }
    }

    fn commit_piece(&mut self, piece: Piece, b: VReg, set: u64, taken: &mut Occupancy) {
        let site = *self.site(piece.block);
        if self.tallies[site.region.at()].is_held {
            taken.mark(piece.start, point(piece.end), set);
        }
        if piece.start == site.start && site.opens_at_start {
            self.shift_at_start(piece.block, b);
        }
        if piece.end == site.end && !site.is_inner && self.shift_at_end(piece.block, b) {
            taken.mark(site.end.saturating_sub(2), point(site.end), set);
        }
    }

    fn commit(&mut self, b: VReg, choice: Choice, taken: &mut Occupancy)
        requires { b.id < MAX_VREGS }
    {
        self.price_choice(choice);
        self.settle(choice.through);
        self.splits.begin(b, choice.bit, choice.through);
        for k in 0..self.nlisted {
            let region = self.listed(k);
            if self.tallies[region.at()].is_held {
                self.splits.pin(b, region);
            }
        }
        for k in 0..self.npieces {
            self.commit_piece(self.piece(k), b, choice.set(), taken);
        }
    }

    /// Splits the bundle if that costs less than the limit, and an eighth less than its slot alone:
    /// a split must gain enough to pay for guesses of frequency that are wrong. The eighth is a
    /// guess too.
    pub fn split(&mut self, vs: &VRegs, b: VReg, wanted: Wanted, taken: &mut Occupancy) -> bool
        requires { Ranged vs.now × (b.id < vs.now.count) }
    {
        if self.regions.len < 2 || self.accesses.full || self.turn == u32::MAX || self.work == 0 {
            return false;
        }
        self.turn += 1;
        self.ntouched = 0;
        if !self.cut(vs, b) {
            return false;
        }
        for k in 0..self.npieces {
            self.tally_piece(self.piece(k), taken);
        }
        let (alone, useful) = self.tally_accesses(b);
        let candidates = wanted.candidates & useful;
        if candidates == 0 {
            return false;
        }
        self.list_all();
        if self.nlisted < 2 || !self.splits.has_room(self.nlisted, self.npieces) {
            return false;
        }
        let mut best = Best {
            choice: None,
            cost: (alone - alone / 8).min(wanted.limit),
        };
        let wish = self.wishes.of(b);
        self.try_all(candidates & wish.favorite, &mut best);
        if best.choice.is_some() {
            // Another register takes moves, each of which costs a part of an access to memory.
            best.cost = best.cost.saturating_sub(wish.frequency / 4);
        }
        self.try_all(candidates & wish.all & !wish.favorite, &mut best);
        self.try_all(candidates & !wish.all, &mut best);
        let Some(choice) = best.choice else {
            return false;
        };
        self.commit(b, choice, taken);
        self.shift_at_entry(b, vs.is_constant(b));
        true
    }
}
