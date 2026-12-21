// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Assigns each bundle a register or a spill slot. Those that cost most to spill for their length
//! go first, and each cluster takes its turn among them for a register over its own length.

ghost { from Rattle.register_alloc.specs.Ranges use AssignedOk, EndsIn, Ranged, Same };
ghost {
  from Rattle.register_alloc.specs.TheConstants use
    order-POINTS as POINTS, vregs-MAX_VREGS as MAX_VREGS
};

use crate::clusters::{CLUSTERS, Cluster, Clusters};
use crate::occupancy;
use crate::occupancy::Occupancy;
use crate::order::{INDICES, Link};
use crate::splitter::{Splitter, Wanted};
use crate::vregs::{Assignment, ID_BITS, MAX_VREGS, VReg, VRegs};
use support::sort;

/// A bundle must cost more than this many times what it takes to save and restore a callee-saved
/// register, to be the first to use it.
const SAVE_COST: u64 = 4;

/// Added to a bundle's length, so that a short bundle does not come first by its length alone.
const LENGTH_BIAS: u64 = 256;

/// A higher cost counts as this one, so that a priority fits in its key.
const MAX_COST: u64 = 1 << 45;

#[derive(Drop)]
pub struct Queue {
    /// Each key is a priority above a bundle's id. The keys are sorted in rising order.
    pub keys: [u64; MAX_VREGS],
    pub len: usize,
}

impl Queue {
    /// Sorting keeps the keys, so each names a bundle. Callers test that the id is below the count,
    /// so that nothing has to be proved of the keys.
    fn queued(&self, k: usize) -> VReg
        requires { k < MAX_VREGS }
    {
        let id = (self.keys[k] & ((1 << ID_BITS) - 1)) as u32;
        VReg { id }
    }

    /// Every bundle that no earlier round spilled gets a register or is spilled now, and one that
    /// is spilled may be split. The clusters take their turns among the bundles.
    pub fn registers(
        &self,
        hinted: &Occupancy,
        vs: &mut VRegs,
        clusters: &mut Clusters,
        splitter: &mut Splitter,
        taken: &mut Occupancy,
    )
        requires { Ranged vs.old × (self.now.len ≤ MAX_VREGS) }
        ensures { Ranged vs.new × Same vs.old vs.new }
    {
        let mut unused = vs.files.kept;
        let mut waiting = clusters.nkeys;
        let mut k = self.len;
        while k > 0 {
            k -= 1;
            while 0 < waiting && waiting <= CLUSTERS && clusters.keys[waiting - 1] >= self.keys[k] {
                waiting -= 1;
                let row = (clusters.keys[waiting] % CLUSTERS as u64) as usize;
                place_cluster(vs, &mut clusters.rows[row], hinted, taken, unused);
            }
            let b = self.queued(k);
            if b.id < vs.count {
                unused &= !place_or_split(vs, b, hinted, splitter, taken, unused);
            }
        }
    }

    /// Gives new slots to the bundles just spilled. Bundles that are never live at once share one.
    /// Each turn packs 32 slots of each class, with `used` as their occupancy, and places at least
    /// one bundle.
    pub fn slots(&self, points: u32, vs: &mut VRegs, used: &mut Occupancy, ends: &mut SlotEnds)
        requires {
            Ranged vs.old
            × (self.now.len ≤ MAX_VREGS)
            × (points ≤ POINTS)
            × (ends.old.gprs + 2 ^ 26 < 2 ^ 32)
            × (ends.old.xmms + 2 ^ 26 < 2 ^ 32)
        }
        ensures {
            Ranged vs.new
            × Same vs.old vs.new
            × (ends.new.gprs ≤ ends.old.gprs + 2 ^ 26)
            × (ends.new.xmms ≤ ends.old.xmms + 2 ^ 26)
        }
    {
        let mut waiting = true;
        let mut turns = 0;
        while waiting && turns < self.len {
            turns += 1;
            waiting = false;
            used.clear(points);
            let base = *ends;
            for k in 0..self.len {
                let b = self.queued(k);
                if b.id < vs.count && pack(vs, b, used, base, ends) {
                    waiting = true;
                }
            }
        }
    }
}

/// A split takes no register that would need a new save. The caller's value of a callee-saved
/// register stays in that register or in its slot.
fn wanted(vs: &VRegs, b: VReg, unused: u64, limit: u64) -> Wanted
    requires { b.id < MAX_VREGS }
{
    let hints = vs.hints[b.id as usize];
    let saved = hints & vs.files.kept;
    let open = vs.file_for(b) & !unused & !vs.files.reserved;
    Wanted {
        candidates: if saved != 0 { saved } else { open },
        limit,
    }
}

/// Whether each register that is `free` for the bundle's whole length would have to be saved first.
fn needs_save(vs: &VRegs, b: VReg, free: u64, unused: u64) -> bool
    requires { b.id < MAX_VREGS }
{
    free != 0 && free & !unused == 0 && vs.hints[b.id as usize] & vs.files.kept == 0
}

/// A split goes before a register that takes a save and a restore, where it costs less than those.
/// Returns what `place_bundle` does.
fn place_or_split(
    vs: &mut VRegs,
    b: VReg,
    hinted: &Occupancy,
    splitter: &mut Splitter,
    taken: &mut Occupancy,
    unused: u64,
) -> u64
    requires { Ranged vs.old × (b.id < vs.old.count) }
    ensures { Ranged vs.new × Same vs.old vs.new }
{
    if let Assignment::Slot { .. } = vs.assigned[b.id as usize] {
        splitter.split(vs, b, wanted(vs, b, unused, u64::MAX), taken);
        return 0;
    }
    let free = vs.free_of(b, vs.file_for(b), taken);
    if needs_save(vs, b, free, unused) {
        let limit = splitter.save_cost(vs, b);
        if splitter.split(vs, b, wanted(vs, b, unused, limit), taken) {
            vs.assigned[b.id as usize] = Assignment::Spilled;
            return 0;
        }
    }
    let best = splitter.wishes.of(b).best_of(free);
    let least = SAVE_COST.saturating_mul(splitter.save_cost(vs, b));
    let placed = place_bundle(vs, b, best, hinted, taken, unused, least);
    if placed == 0 {
        splitter.split(vs, b, wanted(vs, b, unused, u64::MAX), taken);
    }
    placed
}

/// Gives the bundle one of the registers that are `free` for its whole length, or leaves it
/// spilled. Returns the register as a set of one, or the empty set.
fn place_bundle(
    vs: &mut VRegs,
    b: VReg,
    free: u64,
    hinted: &Occupancy,
    taken: &mut Occupancy,
    unused: u64,
    least: u64,
) -> u64
    requires { Ranged vs.old × (b.id < vs.old.count) }
    ensures { Ranged vs.new × Same vs.old vs.new }
{
    let chosen = choose(vs, b, free, hinted, unused, least);
    vs.assigned[b.id as usize] = chosen;
    let Assignment::Reg { bit } = chosen else {
        return 0;
    };
    vs.occupy(b, taken, 1 << bit);
    1 << bit
}

/// Gives the cluster a free register for its length, or leaves it spilled. It takes no callee-saved
/// register that nothing uses yet, since a cluster does not repay the save at entry.
fn place_cluster(
    vs: &VRegs,
    c: &mut Cluster,
    hinted: &Occupancy,
    taken: &mut Occupancy,
    unused: u64,
) {
    c.assigned = Assignment::Spilled;
    if c.first > c.last || c.last as usize >= INDICES {
        return;
    }
    // A cluster that starts with a write needs its register only from that write.
    let start = 2 * c.first + !c.loads as u32;
    let end = 2 * c.last + 2;
    let free = vs.file_for(c.bundle) & !taken.within(start, end) & !unused;
    if free != 0 {
        let unasked = free & !hinted.within(start, end);
        c.assigned = first_unasked(free, unasked, vs.files.kept);
    }
    if let Assignment::Reg { bit } = c.assigned {
        taken.mark(start, end, 1 << bit);
    }
}

/// A cost for each point at which a register is held.
pub fn density(cost: u64, length: u64) -> u64
    requires { length ≤ 2 ^ 50 }
    ensures { result < 2 ^ 40 }
{
    let counted = if cost < MAX_COST { cost } else { MAX_COST };
    1 + counted / (length + LENGTH_BIAS)
}

/// The bundle's place in the queue. One that holds a caller's callee-saved register comes last.
fn priority(vs: &VRegs, b: VReg) -> u64
    requires { Ranged vs.now × (b.id < vs.now.count) }
    ensures { result < 2 ^ 40 }
{
    if vs.hints[b.id as usize] & vs.files.kept != 0 {
        return 0;
    }
    density(vs.spill_costs[b.id as usize], vs.length(b))
}

/// Queues the bundles, and drops the hints that cannot be met for a whole bundle. A bundle that
/// outlives a call still marks them in `hinted`, since its split may meet them. The bundles that
/// hold the caller's callee-saved registers come last and mark nothing, since `SAVE_COST` decides
/// who may displace them. One whose register is spared keeps its hint, or it would lose the
/// register where it is free.
pub fn prepare(vs: &mut VRegs, fixed: &Occupancy, hinted: &mut Occupancy, q: &mut Queue)
    requires { Ranged vs.old }
    ensures { Ranged vs.new × Same vs.old vs.new × (q.new.len ≤ MAX_VREGS) }
{
    q.len = 0;
    let kept = vs.files.kept;
    let spared = kept & !vs.files.all;
    for id in 0..vs.count {
        let b = VReg { id };
        if vs.bundles[b.id as usize].id != b.id {
            continue;
        }
        if let Link::To { .. } = vs.firsts[b.id as usize] {
            let hints = vs.hints[b.id as usize];
            q.keys[q.len] = priority(vs, b) << ID_BITS | b.id as u64;
            q.len += 1;
            if hints != 0 {
                let open = vs.free_of(b, hints | vs.file_for(b), fixed);
                vs.hints[b.id as usize] = hints & (open | spared);
                let marked = if open & !kept == 0 {
                    hints
                } else {
                    hints & open
                };
                vs.occupy(b, hinted, marked & !kept);
            }
        }
    }
    sort::sort(&mut q.keys[..q.len]);
}

/// The first register of a nonempty set, caller-saved ones first.
fn first(set: u64, kept: u64) -> Assignment
    requires { (0 < set) × (set < 2 ^ 64) }
    ensures { AssignedOk result }
{
    let caller_saved = set & !kept;
    let bit = u64::trailing_zeros(if caller_saved != 0 { caller_saved } else { set });
    Assignment::Reg { bit }
}

/// The first of the registers that no bundle asks for, or else the first that is free.
fn first_unasked(free: u64, unasked: u64, kept: u64) -> Assignment
    requires { (0 < free) × (free < 2 ^ 64) × (unasked < 2 ^ 64) }
    ensures { AssignedOk result }
{
    first(if unasked != 0 { unasked } else { free }, kept)
}

/// `hinted` are the registers that other bundles ask for, and `unused` those that take a save and
/// that nothing uses yet. One of those goes to a bundle that costs more than `least`.
fn choose(vs: &VRegs, b: VReg, free: u64, hinted: &Occupancy, unused: u64, least: u64) -> Assignment
    requires { Ranged vs.now × (b.id < vs.now.count) × (free < 2 ^ 64) }
    ensures { AssignedOk result }
{
    let cost = vs.spill_costs[b.id as usize];
    let hints = vs.hints[b.id as usize];
    let kept = vs.files.kept;
    let cheap = free & !unused;
    if free & hints != 0 {
        first(free & hints, kept)
    } else if cheap != 0 {
        first_unasked(cheap, vs.free_of(b, cheap, hinted), kept)
    } else if free != 0 && cost > least && hints & kept == 0 {
        first(free, kept)
    } else {
        Assignment::Spilled
    }
}

/// One past the last spill slot of each class.
#[derive(Clone, Copy)]
pub struct SlotEnds {
    pub gprs: u32,
    pub xmms: u32,
}

impl SlotEnds {
    /// Slot `bit % 32` after `base`, in the class of `bit`.
    fn take_slot(self, bit: u32, ends: &mut SlotEnds) -> u32
        requires {
            (bit < 64)
            × (self.gprs + 32 < 2 ^ 32)
            × (self.xmms + 32 < 2 ^ 32)
            × EndsIn self ends.old
        }
        ensures {
            EndsIn self ends.new × (ends.old.gprs ≤ ends.new.gprs) × (ends.old.xmms ≤ ends.new.xmms)
        }
    {
        if bit < 32 {
            let n = self.gprs + bit;
            if n == ends.gprs {
                ends.gprs += 1;
            }
            n
        } else {
            let n = self.xmms + (bit - 32);
            if n == ends.xmms {
                ends.xmms += 1;
            }
            n
        }
    }
}

/// Gives the bundle a slot if it is waiting for one and one is free. Answers whether it goes on
/// waiting. A constant takes no room.
fn pack(vs: &mut VRegs, b: VReg, used: &mut Occupancy, base: SlotEnds, ends: &mut SlotEnds) -> bool
    requires {
        Ranged vs.old
        × (b.id < vs.old.count)
        × (base.gprs + 32 < 2 ^ 32)
        × (base.xmms + 32 < 2 ^ 32)
        × EndsIn base ends.old
    }
    ensures { Ranged vs.new × Same vs.old vs.new × EndsIn base ends.new }
{
    if let Assignment::Spilled = vs.assigned[b.id as usize] {
        if vs.is_constant(b) {
            vs.assigned[b.id as usize] = Assignment::Slot { n: vs.files.first };
            return false;
        }
        let free = vs.free_of(b, occupancy::bits(vs.class(b)), used);
        if free == 0 {
            return true;
        }
        let bit = u64::trailing_zeros(free);
        vs.occupy(b, used, 1 << bit);
        let n = base.take_slot(bit, ends);
        vs.assigned[b.id as usize] = Assignment::Slot { n };
    }
    false
}
