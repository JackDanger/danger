// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether `vector` is to see a loop before it is unrolled.

ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.Bounds.Unrolling use Blocks };
ghost { from Rattle.simplify.specs.View use Analyzed };

use crate::analyses::Analyses;
use crate::blocks::rows_of;
use crate::sink::merged::rows::{ROW, loads_words};
use crate::ssa::roles::{Role, Roles};
use crate::unroll::chains::is_chain;
use crate::unroll::counted::{MAX_TRIPS, Tables, Unrolling, has_lanes};
use crate::unroll::measure::def;
use crate::walk::bytes::masks;
use ids::{Class, Label, Run};
use machine::Width;
use mid::{Addr, BLOCKS, Base, BinOp, Func, INSTS, Index, Inst, Operand, REGS, Reg, Term, Test};
use mid_flow::loops::Within;
use mid_func::operand::same_addr;
use support::word;

/// The bytes of a vector register.
const VECTOR_BYTES: u32 = 16;

/// The fewest turns of a loop that waits.
const MIN_TURNS: u32 = 4;

/// The fewest lines that compute in a loop over wider lanes that waits, its counter's step among
/// them.
const MIN_WORKS: u32 = 8;

/// The same in such a loop that fills no local array.
const MIN_FAR_WORKS: u32 = 2;

/// The fewest turns at which a loop that only reads wider lanes waits.
const MIN_READ_TURNS: u32 = 16;

/// The turns that fill one vector of words. Under twice as many, a loop waits only with just these.
const MIN_WORD_TURNS: u32 = 4;

/// The fewest turns at which a loop that updates a local array waits.
const MIN_UPDATES: u32 = 16;

/// A loop has a block for each of its tests until `chain` fuses them. The limit does not hold for
/// a chain (`is_chain`), which is joined before `vector` runs.
const MAX_WAITING_BLOCKS: u32 = 8;

/// What the blocks of a loop do with memory, as far as `waits` asks.
#[derive(Clone, Copy)]
struct Touches {
    far_bytes: bool,
    local_bytes: bool,
    fills_local: bool,
    stores: bool,
    tests: bool,
    /// A shift left or a product, as where bytes are joined into a word.
    joins: bool,
    /// The bytes of the widest load, and of the widest store.
    loaded: u32,
    stored: u32,
    /// Lines that compute, the counter's step among them.
    works: u32,
    local_loads: bool,
    loads: u32,
    /// The first local place that the loop loads, and whether it stores there again.
    first_local: Option<Addr>,
    updates: bool,
    floats: bool,
    /// A shift left by a count that rises, and a select.
    places: bool,
    picks: bool,
}

fn is_indexed(addr: Addr) -> bool {
    matches!(addr.index, Index::Scaled { .. })
}

/// Whether the count of a shift was taken from a number, so that it falls as the counter rises.
fn falls(f: &Func, t: &Tables, count: Reg) -> bool
    requires { Good f.now }
{
    let whole = match def(f, t, count) {
        Inst::Zext { src, .. }
        | Inst::Bin {
            op: BinOp::And,
            lhs: Operand::Reg { reg: src },
            ..
        } => def(f, t, src),
        whole => whole,
    };
    matches!(
        whole,
        Inst::Bin {
            op: BinOp::Sub | BinOp::Xor,
            ..
        }
    )
}

impl Touches {
    /// Whether a loop over lanes of 16 or 32 bits is better seen by `vector` first. One that loads
    /// and stores them takes much work, or a little if it fills no local array. One that only
    /// reads them, and nothing local, takes a little work and many turns.
    fn gains_from_wider_lanes(self, turns: u32) -> bool {
        let loads_lanes = self.loaded >= 2 && self.loaded <= 4;
        if self.stored >= 2 && self.stored <= 4 && loads_lanes {
            let least = if self.fills_local {
                MIN_WORKS
            } else {
                MIN_FAR_WORKS
            };
            return self.works >= least;
        }
        let reads_far = !self.stores && !self.local_loads;
        reads_far && loads_lanes && self.works >= MIN_FAR_WORKS && turns >= MIN_READ_TURNS
    }

    /// Whether the loop marks in a local array what it finds in far bytes, as a first difference is
    /// found. The bytes that it tests fit the lanes of a vector register.
    fn marks_bytes(self, turns: u32) -> bool {
        let lane = self.loaded.max(self.stored);
        self.tests && self.far_bytes && !self.local_loads && lane == 1 && turns >= VECTOR_BYTES
    }

    /// Whether the loop computes bytes from bytes, and they fill whole vector registers. So many
    /// bytes don't fit a register each.
    fn maps_bytes(self, turns: u32) -> bool {
        let is_bytes = self.loaded == 1 && self.stored == 1;
        is_bytes && self.works >= MIN_FAR_WORKS && turns % VECTOR_BYTES == 0
    }

    /// Whether the loop computes words from far words, and they fill some vector registers.
    fn maps_words(self, turns: u32) -> bool {
        let is_words = self.loaded == 8 && self.stored == 8 && !self.local_loads;
        let fills = turns == MIN_WORD_TURNS || turns >= 2 * MIN_WORD_TURNS;
        is_words && self.works >= MIN_FAR_WORKS && fills
    }

    /// Whether the loop joins far words of two places and folds what comes of them, which fills
    /// whole vector registers.
    fn folds_words(self, turns: u32) -> bool {
        let only_reads = self.loaded == 8 && !self.stores && !self.local_loads && self.loads >= 2;
        let is_plain = !self.joins && !self.floats && self.works > MIN_FAR_WORKS;
        only_reads && is_plain && turns as usize % ROW == 0
    }

    /// Whether the loop only tests one far value a turn, as `contains` does, and its values fill a
    /// word or more.
    fn seeks(self, turns: u32) -> bool {
        let only_tests = self.tests && !self.stores && !self.joins && !self.local_loads;
        only_tests && self.loads == 1 && self.loaded <= 4 && turns.saturating_mul(self.loaded) >= 8
    }

    /// Whether the loop stores back to the element of a local array that it loads first. Floats,
    /// and fewer integers, gain more from a register each.
    fn updates_lanes(self, turns: u32) -> bool {
        self.updates && turns >= MIN_UPDATES && !self.floats
    }

    /// Whether the loop gathers tests of bytes as the bits of a word. Once it is unrolled, the walk
    /// takes them from the top bits of lanes.
    fn gathers_flags(self, turns: u32) -> bool {
        let tests_bytes = (self.tests || self.picks) && self.loaded == 1;
        tests_bytes && self.places && !self.stores && masks::is_count(turns)
    }

    fn note_flags(&mut self, f: &Func, t: &Tables, inst: Inst)
        requires { Good f.now }
    {
        match inst {
            Inst::Bin {
                op: BinOp::Shl,
                rhs: Operand::Reg { reg },
                ..
            } => self.places |= !falls(f, t, reg),
            Inst::Select { .. } => self.picks = true,
            _ => {}
        }
    }

    fn note(&mut self, inst: Inst) {
        if let Inst::Bin { .. }
        | Inst::FloatBin { .. }
        | Inst::Select { .. }
        | Inst::FloatNeg { .. }
        | Inst::IntToFloat { .. }
        | Inst::FloatToInt { .. } = inst
        {
            self.works = self.works.saturating_add(1);
        }
        match inst {
            Inst::Load { w, addr, .. } => {
                self.loaded = self.loaded.max(word::bytes(w));
                self.loads = self.loads.saturating_add(1);
                match addr.base {
                    Base::Reg { .. } => self.far_bytes |= w == Width::W8,
                    Base::Area => {
                        self.local_loads = true;
                        self.first_local = self.first_local.or(Some(addr));
                        self.local_bytes |= w == Width::W8;
                    }
                }
            }
            Inst::Store { w, addr, .. } => {
                self.stored = self.stored.max(word::bytes(w));
                self.stores = true;
                if let Base::Area = addr.base {
                    self.fills_local = true;
                    if let Some(first) = self.first_local {
                        self.updates |= is_indexed(addr) && same_addr(first, addr);
                    }
                }
            }
            Inst::Set { .. } => self.tests = true,
            Inst::FloatBin { .. } => self.floats = true,
            Inst::Bin {
                op: BinOp::Shl | BinOp::Mul | BinOp::Rol,
                ..
            } => self.joins = true,
            _ => {}
        }
    }

    fn note_block(&mut self, f: &Func, t: &Tables, block: Label)
        requires { Good f.now × (block.id < f.now.nblocks) }
    {
        let insts = f.blocks[block.id as usize].insts;
        for row in insts.first..insts.first + insts.len {
            self.note(f.insts[row as usize]);
            self.note_flags(f, t, f.insts[row as usize]);
        }
    }
}

fn touches_of(f: &Func, t: &Tables, blocks: Run) -> Touches
    requires { Good f.now × Blocks f.now t.now blocks }
{
    let mut seen = Touches {
        far_bytes: false,
        local_bytes: false,
        fills_local: false,
        stores: false,
        tests: false,
        joins: false,
        loaded: 0,
        stored: 0,
        works: 0,
        local_loads: false,
        loads: 0,
        first_local: None,
        updates: false,
        floats: false,
        places: false,
        picks: false,
    };
    for k in 0..blocks.len {
        seen.note_block(f, t, t.members[(blocks.first + k) as usize]);
    }
    seen
}

fn stores_byte(f: &Func, block: Label) -> bool
    requires { Good f.now × (block.id < f.now.nblocks) }
{
    let insts = f.blocks[block.id as usize].insts;
    for row in insts.first..insts.first + insts.len {
        if let Inst::Store { w, .. } = f.insts[row as usize] {
            if w == Width::W8 {
                return true;
            }
        }
    }
    false
}

/// How far the searches for what lies round a loop go in the order of blocks, to each side.
const REACH: usize = 256;

/// The rows of the order that lie near the block.
pub fn near(a: &Analyses, block: Label) -> (usize, usize)
    requires { block.id < BLOCKS }
    ensures { result.1 ≤ a.now.graph.norder }
{
    let at = a.graph.rank[block.id as usize] as usize;
    (at.saturating_sub(REACH), a.graph.norder.min(at + REACH))
}

/// Whether the loop round this one stores a byte, for which a load of a vector would wait.
fn stores_bytes_around(f: &Func, a: &Analyses, head: Label) -> bool
    requires { Good f.now × Analyzed a.now f.now × (head.id < f.now.nblocks) }
{
    let Within::Loop { head: outer } = a.loops.parent_loop[head.id as usize] else {
        return false;
    };
    let (from, to) = near(a, head);
    for i in from..to {
        let block = a.graph.order[i];
        if a.loops.is_in(outer, block) && stores_byte(f, block) {
            return true;
        }
    }
    false
}

/// Whether the block lies directly in `outer`, or directly in a loop inside it other than `head`.
fn is_beside(a: &Analyses, outer: Label, head: Label, block: Label) -> bool
    requires { block.id < BLOCKS }
{
    let Within::Loop { head: own } = a.loops.innermost(block) else {
        return false;
    };
    let Within::Loop { head: round } = a.loops.parent_loop[own.id as usize % BLOCKS] else {
        return own.id == outer.id;
    };
    own.id == outer.id || (round.id == outer.id && own.id != head.id)
}

/// Whether a loop round this one stores a byte beside it, for which a load of a vector would wait.
fn stores_beside(f: &Func, a: &Analyses, head: Label) -> bool
    requires { Good f.now × Analyzed a.now f.now × (head.id < f.now.nblocks) }
{
    let Within::Loop { head: outer } = a.loops.parent_loop[head.id as usize] else {
        return false;
    };
    let (from, to) = near(a, head);
    for i in from..to {
        let block = a.graph.order[i];
        if is_beside(a, outer, head, block) && stores_byte(f, block) {
            return true;
        }
    }
    false
}

fn stores_item(f: &Func, block: Label) -> bool
    requires { Good f.now × (block.id < f.now.nblocks) }
{
    let insts = f.blocks[block.id as usize].insts;
    for row in insts.first..insts.first + insts.len {
        if let Inst::Store { w, addr, .. } = f.insts[row as usize] {
            if w != Width::W64 && matches!(addr.base, Base::Area) && !is_indexed(addr) {
                return true;
            }
        }
    }
    false
}

fn is_directly_in(a: &Analyses, outer: Label, block: Label) -> bool
    requires { block.id < BLOCKS }
{
    match a.loops.innermost(block) {
        Within::Loop { head } => head.id == outer.id,
        _ => false,
    }
}

/// Whether the loop round this one stores single items of a local array itself.
fn stores_items(f: &Func, a: &Analyses, head: Label) -> bool
    requires { Good f.now × Analyzed a.now f.now × (head.id < f.now.nblocks) }
{
    let Within::Loop { head: outer } = a.loops.parent_loop[head.id as usize] else {
        return false;
    };
    let (from, to) = near(a, head);
    for i in from..to {
        let block = a.graph.order[i];
        if is_directly_in(a, outer, block) && stores_item(f, block) {
            return true;
        }
    }
    false
}

/// Whether there is a loop round this one, and it stores no byte beside it.
fn repeats_clear(f: &Func, a: &Analyses, head: Label) -> bool
    requires { Good f.now × Analyzed a.now f.now × (head.id < f.now.nblocks) }
{
    matches!(a.loops.parent_loop[head.id as usize], Within::Loop { .. })
        && !stores_beside(f, a, head)
}

/// Whether the loop loads enough bytes to fill a vector register, or half of one if it only tests
/// them, so that `vector` is to see it first. One that fills a local array is unrolled, which hands
/// each value on, and so is one that only reads such an array whose bytes may just have been stored
/// one by one. A loop over wider lanes that `gains_from_wider_lanes` takes waits too, and so does
/// one that `marks_bytes`, `seeks`, `maps_bytes` or, where `repeats_clear` holds, `updates_lanes`
/// takes.
pub fn waits(f: &Func, a: &Analyses, t: &Tables, blocks: Run, turns: u32, kind: Unrolling) -> bool
    requires { Good f.now × Analyzed a.now f.now × Blocks f.now t.now blocks }
{
    if kind != Unrolling::Early || turns > MAX_TRIPS || turns < MIN_TURNS {
        return false;
    }
    if blocks.len > MAX_WAITING_BLOCKS && !is_chain(f, a, t.members[blocks.first as usize]) {
        return false;
    }
    let seen = touches_of(f, t, blocks);
    if seen.gathers_flags(turns) {
        return false;
    }
    // A short loop's loads of a vector would wait for those stores in each turn round it.
    let is_short = turns.saturating_mul(seen.loaded) <= 2 * VECTOR_BYTES;
    if is_short && seen.local_loads && stores_items(f, a, t.members[blocks.first as usize]) {
        return false;
    }
    if seen.gains_from_wider_lanes(turns) || seen.marks_bytes(turns) || seen.seeks(turns) {
        return true;
    }
    if seen.maps_words(turns) || seen.folds_words(turns) {
        return true;
    }
    let head = t.members[blocks.first as usize];
    // One register's bytes cost less one by one than the wait for a byte that was just stored.
    if seen.maps_bytes(turns) && (turns > VECTOR_BYTES || !stores_beside(f, a, head)) {
        return true;
    }
    if seen.updates_lanes(turns) && repeats_clear(f, a, head) {
        return true;
    }
    if turns < VECTOR_BYTES / 2 {
        return false;
    }
    let only_tests = seen.tests && !seen.stores && !seen.joins;
    if seen.fills_local || (turns < VECTOR_BYTES && !only_tests) {
        return false;
    }
    seen.far_bytes || (seen.local_bytes && !stores_bytes_around(f, a, head))
}

/// How many blocks lie between a loop and the tests that `vector` wrote before it.
const MAX_GUARDS: u32 = 8;

fn above(a: &Analyses, block: Label) -> Label {
    a.dom.idom[block.id as usize % BLOCKS]
}

/// The nearest test on the way down to the loop.
fn test_above(f: &Func, a: &Analyses, head: Label) -> Option<Label>
    requires { Good f.now }
{
    let mut at = above(a, head);
    for counter in 0..MAX_GUARDS {
        if at.id as usize >= f.nblocks {
            return None;
        }
        if let Term::Branch { .. } = f.blocks[at.id as usize].term {
            return Some(at);
        }
        at = above(a, at);
    }
    None
}

/// The block next below `test` on the way down to `block`, if that is short.
fn arm_toward(a: &Analyses, test: Label, block: Label) -> Option<Label> {
    let mut at = block;
    for counter in 0..MAX_GUARDS {
        if above(a, at).id == test.id {
            return Some(at);
        }
        at = above(a, at);
    }
    None
}

fn is_only_from_above(f: &Func, a: &Analyses, block: Label) -> bool
    requires { Good f.now × Analyzed a.now f.now }
{
    (block.id as usize) < f.nblocks && a.graph.npreds(block) == 1
}

/// Whether the test before the loop picks between it and code on lanes. The loop then takes only
/// the runs that the lanes can't, and copies of it would seldom run.
pub fn stands_by(f: &Func, a: &Analyses, head: Label) -> bool
    requires { Good f.now × Analyzed a.now f.now × (head.id < f.now.nblocks) }
{
    let Some(test) = test_above(f, a, head) else {
        return false;
    };
    let Some(own) = arm_toward(a, test, head) else {
        return false;
    };
    if has_lanes(f, rows_of(f, head)) {
        return false;
    }
    let (from, to) = near(a, head);
    for i in from..to {
        let other = a.graph.order[i];
        if let Some(arm) = arm_toward(a, test, other) {
            let is_other_way = arm.id != own.id && is_only_from_above(f, a, arm);
            if is_other_way && has_lanes(f, rows_of(f, other)) {
                return true;
            }
        }
    }
    false
}

/// How many lines of the block load or store.
fn accesses(f: &Func, block: Label) -> u32
    requires { Good f.now × (block.id < f.now.nblocks) }
{
    let insts = f.blocks[block.id as usize].insts;
    let mut count = 0u32;
    for row in insts.first..insts.first + insts.len {
        let touches = matches!(
            f.insts[row as usize],
            Inst::Load { .. } | Inst::Store { .. }
        );
        count = count.saturating_add(touches as u32);
    }
    count
}

/// Whether the test before the loop may send a run through a loop of one block with as many loads
/// and stores first, as `chain` writes. This loop then takes short runs and last turns.
pub fn follows_twin(f: &Func, a: &Analyses, t: &Tables, blocks: Run) -> bool
    requires { Good f.now × Analyzed a.now f.now × Blocks f.now t.now blocks }
{
    let mut own = 0u32;
    for n in 0..blocks.len {
        own = own.saturating_add(accesses(f, t.members[(blocks.first + n) as usize]));
    }
    if own == 0 {
        return false;
    }
    let head = t.members[blocks.first as usize];
    let Some(test) = test_above(f, a, head) else {
        return false;
    };
    let Some(way) = arm_toward(a, test, head) else {
        return false;
    };
    if is_only_from_above(f, a, way) {
        return false;
    }
    let (from, to) = near(a, head);
    for i in from..to {
        let other = a.graph.order[i];
        if a.loops.is_head[other.id as usize] && other.id != head.id {
            if let Some(arm) = arm_toward(a, test, other) {
                if arm.id != way.id && is_only_from_above(f, a, arm) && accesses(f, other) == own {
                    return true;
                }
            }
        }
    }
    false
}

/// The length of the block's first copy, or 0.
fn copied_in(f: &Func, block: Label) -> u32
    requires { Good f.now × (block.id < f.now.nblocks) }
{
    let insts = f.blocks[block.id as usize].insts;
    for row in insts.first..insts.first + insts.len {
        if let Inst::Copy { len, .. } = f.insts[row as usize] {
            return len;
        }
    }
    0
}

/// Whether the test before the loop is against the length of a copy on its other way. The loop then
/// takes only the ranges that meet.
pub fn backs_copy(f: &Func, a: &Analyses, head: Label) -> bool
    requires { Good f.now × (head.id < f.now.nblocks) }
{
    let entry = above(a, head);
    let test = above(a, entry);
    if test.id as usize >= f.nblocks {
        return false;
    }
    let term = f.blocks[test.id as usize].term;
    let Term::Branch {
        test: Test::Int {
            rhs: Operand::Imm { bits },
            ..
        },
        yes,
        no,
    } = term
    else {
        return false;
    };
    let other = if yes.id == entry.id { no } else { yes };
    (other.id as usize) < f.nblocks && bits > 0 && copied_in(f, other) as u64 == bits
}

/// The fewest floats that a loop carries side by side for packs to take them as they stand.
const MANY_FLOATS: u32 = 4;

fn reads_float(f: &Func, roles: &Roles, line: Inst) -> bool {
    let Inst::Move {
        src: Operand::Reg { reg },
        ..
    } = line
    else {
        return false;
    };
    let id = reg.id as usize % REGS;
    f.classes[id] == Class::Float && matches!(roles.of[id], Role::Phi { .. })
}

/// Whether the loop carries that many. Copies of its turn would share loads between other lanes.
pub fn carries_floats(f: &Func, roles: &Roles, head: Label) -> bool {
    let insts = f.blocks[head.id as usize % BLOCKS].insts;
    let mut floats: u32 = 0;
    for k in 0..insts.len {
        let line = f.insts[(insts.first as usize + k as usize) % INSTS];
        floats = floats.saturating_add(reads_float(f, roles, line) as u32);
    }
    floats >= MANY_FLOATS
}

/// Whether packs may take the loop as it stands.
pub fn suits_packs(f: &Func, roles: &Roles, head: Label) -> bool {
    let insts = f.blocks[head.id as usize % BLOCKS].insts;
    let lines = f.insts.iter().skip(insts.first as usize);
    lines
        .take(insts.len as usize)
        .any(|line| matches!(*line, Inst::FloatBin { .. }))
        && carries_floats(f, roles, head)
}

/// Whether a turn works on two rows of words, which take lanes as the turn stands.
pub fn works_on_rows(f: &Func, t: &Tables, blocks: Run) -> bool {
    let members = t.members.iter().skip(blocks.first as usize);
    members.take(blocks.len as usize).any(|b| loads_words(
        f,
        f.blocks[b.id as usize % BLOCKS].insts,
        2 * ROW,
    ))
}
