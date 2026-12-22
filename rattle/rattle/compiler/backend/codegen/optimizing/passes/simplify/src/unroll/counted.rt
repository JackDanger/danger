// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The search for loops to unroll: innermost loops that a counter ends, or whose turns `running`
//! counts. It reads SSA form, and nothing rests on its answer.

ghost { from Rattle.mid.specs.TheConstants use BLOCKS, INSTS };
ghost { from Rattle.mid_flow.specs.Ends use Ends };
ghost { from Rattle.mid_flow.specs.Flow use Linked };
ghost { from Rattle.mid_flow.specs.Nest use Nest };
ghost { from Rattle.mid_flow.specs.Tree use InOrder };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.Bounds.Unrolling use Blocks, Rows };
ghost { from Rattle.simplify.specs.View use Analyzed };
ghost {
  from Rattle.simplify.specs.TheConstants use
    unroll-counted-MEMBERS as MEMBERS, unroll-counted-PLANS as PLANS
};
ghost { from RattleLemmas.Tests use Passes as T };

use crate::analyses::Analyses;
use crate::motion::hoist::has_call;
use crate::ssa::roles::Roles;
use crate::unroll::budget::{note_growth, yields};
use crate::unroll::count::{Count, count_of, is_negative, sum_of, trip_count};
use crate::unroll::measure::{Measure, leaves, measure_loops, note_writers};
use crate::unroll::moves::{copies_or_fills, gathers_bits, only_copies};
use crate::unroll::running::Trial;
use crate::unroll::searches::searches_far;
use crate::unroll::sides::{Sides, Turn};
use crate::unroll::{items, periods, running, sides, triangles, waiting, ways};
use crate::walk::deciding::lookup::chain::successor;
use ids::{Label, Run};
use machine::Width;
use mid::{BLOCKS, Cond, Func, INSTS, Operand, REGS, Reg, Term, Test};
use mid_flow::loops::Within;
use mid_func::lanes::shows_vector;
use mid_func::operand::{imm, is_imm, reg, same_test};
use support::{run, word};

pub const PLANS: usize = 256;

/// A loop of more blocks is not unrolled by its counter.
pub const MAX_BLOCKS: usize = 12;

pub const MEMBERS: usize = PLANS * MAX_BLOCKS;

/// What the copies run under.
#[derive(Clone, Copy)]
pub enum Guard {
    /// The copies are every turn of the loop.
    None,
    /// A test of the counter against a constant.
    Fixed { test: Test },
    /// `counter < base - less`. The entry skips the fast loop unless `least <= base`, which keeps
    /// the subtraction from wrapping and short loops out. `least` is `less` or more.
    Below {
        counter: Reg,
        base: Reg,
        less: u64,
        least: u64,
    },
    /// `base + more < counter`. The entry skips the fast loop unless `base` is small enough for the
    /// sum, and the counter starts at `least` or more.
    Above {
        counter: Reg,
        base: Reg,
        more: u64,
        least: u64,
    },
}

/// How much of the loop the plan lists.
#[derive(Clone, Copy, PartialEq)]
pub enum Part {
    Whole,
    /// One way round it. The rest of the loop comes back through the gate.
    Way,
    /// A way that is entered at its head alone, so that its old form may stay a loop of its own.
    LoneWay,
}

/// A loop to unroll. `blocks` is a run of the table of members, with the head first.
#[derive(Clone, Copy)]
pub struct Plan {
    pub entry: Label,
    pub blocks: Run,
    pub copies: u32,
    pub guard: Guard,
    pub part: Part,
    pub sides: Sides,
}

#[derive(Drop)]
pub struct Tables {
    pub plans: [Plan; PLANS],
    pub nplans: usize,
    pub members: [Label; MEMBERS],
    pub nmembers: usize,
    /// The way whose count is being read, or no row.
    pub way: Run,
    pub measures: [Measure; BLOCKS],
    /// The row that writes each register. An old entry does no harm: see `def`.
    pub writer: [u32; REGS],
    /// The last search left a loop for `vector` to see first.
    pub waited: bool,
    /// It gave guards to a plan that copies every turn.
    pub guards_whole: bool,
    /// Some loop that is copied whole ends at a register.
    pub went_apart: bool,
    /// `vector` has written loops, whose turns may be few.
    pub widened: bool,
    /// The last loop that this search planned together with the loop inside it.
    pub nest: Within,
    /// What the plans for the function in hand have cost so far, apart from those of `plan_way`.
    pub grown: u32,
    /// Once they have cost more than this, a loop whose copies would run once stays. At twice this
    /// the function is unrolled no more.
    pub allowed: u32,
    pub running: running::Tables,
}

impl Tables {
    /// A loop that waited for `vector` in vain still wants its turn.
    pub fn after_vector(&self) -> Unrolling {
        if self.waited {
            Unrolling::Full
        } else {
            Unrolling::Wide
        }
    }
}

/// Which loops a search looks for: those to unroll fully, or those to give a fast loop, which takes
/// several turns at a time.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Unrolling {
    /// Fully, but for the loops that `vector` may take.
    Early,
    Full,
    Partial,
    /// Fully, but only loops on lanes, and none whose next loop out calls.
    Wide,
    /// As `Partial`, by the length of a short table that the loop reads round and round.
    Periods,
}

impl Unrolling {
    /// Whether a loop gets a fast loop before it.
    pub fn is_fast(self) -> bool {
        matches!(self, Unrolling::Partial | Unrolling::Periods)
    }
}

/// Limits on a loop that is unrolled fully: its turns, and the cost of all of them.
pub const MAX_TRIPS: u32 = 32;

/// A loop that makes a bit of each byte may fill a word, since its turns become a few lines.
pub const MAX_COPIES: u32 = 64;

pub const MAX_FULL_COST: u32 = 800;

/// A fast loop takes this many turns at a time, where a turn costs no more than the limit.
const UNROLL_FACTOR: u32 = 4;

const MAX_PARTIAL_COST: u32 = 28;

/// A test that can leave stays in each copy, so a loop that is copied whole has at most this many
/// exits.
const MAX_EXITS: u32 = 3;

/// A probe of a table ends at a hit, at a gap or by its counter, and is seldom long.
const PROBE_WAYS_ON: u32 = 3;

/// A copy or a fill of more turns is left to later steps.
const MAX_MOVES: u32 = 8;

/// The most that a turn may cost of a nested loop that searches a whole list.
const MAX_SEARCH_COST: u32 = 10;

/// A loop that counts fewer turns from 0 skips the fast loop, whose tests would be mispredicted.
const MIN_PARTIAL_TRIPS: u64 = 24;

/// The same for a loop on lanes, each turn of which takes several items.
const MIN_WIDE_TRIPS: u64 = 8;

pub fn fixed(cond: Cond, count: Count, bits: u64) -> Guard {
    Guard::Fixed {
        test: Test::Int {
            cond,
            w: count.w,
            lhs: reg(count.phi),
            rhs: imm(bits),
        },
    }
}

/// How many turns a fast loop takes at a time: of longer ones fewer, so that they come to no more
/// code than those of the longest turn that it takes four times.
fn copies_of(cost: u32) -> u32 {
    if cost <= MAX_PARTIAL_COST {
        UNROLL_FACTOR
    } else {
        UNROLL_FACTOR * MAX_PARTIAL_COST / cost
    }
}

/// The test under which so many turns of a fast loop need no test of the counter, or `None`.
pub fn guard_for(f: &Func, t: &Tables, count: Count, copies: u32) -> Guard
    requires { Good f.now }
{
    guard_from(f, t, count, copies, MIN_PARTIAL_TRIPS)
}

/// The same for a fast loop that is skipped where fewer than `least` turns are left.
pub fn guard_from(f: &Func, t: &Tables, count: Count, copies: u32, least: u64) -> Guard
    requires { Good f.now }
{
    let last = word::add(
        word::mul(word::sub(copies as u64, 1), count.step),
        count.ahead,
    );
    let reach = match count.cond {
        Cond::Ule => word::sub(last, 1),
        Cond::Uge => word::add(last, 1),
        _ => last,
    };
    match count.bound {
        Operand::Imm { bits } => {
            let limit = word::sub(bits, reach);
            if count.goes_up() && limit < bits {
                return fixed(Cond::Ult, count, limit);
            }
            if count.goes_down() && limit > bits {
                return fixed(Cond::Ugt, count, limit);
            }
        }
        Operand::Reg { reg: bound } => {
            let sum = sum_of(f, t, bound);
            if count.goes_up() && (sum.by == 0 || is_negative(sum.by)) && count.w == Width::W64 {
                let less = word::sub(reach, sum.by);
                return Guard::Below {
                    counter: count.phi,
                    base: sum.base,
                    less,
                    least: word::add(less, word::mul(least, count.step)),
                };
            }
            if count.goes_down() && count.w == Width::W64 {
                return Guard::Above {
                    counter: count.phi,
                    base: bound,
                    more: word::neg(reach),
                    least: word::mul(least, word::neg(count.step)),
                };
            }
        }
    }
    Guard::None
}

/// A nested loop that its data can end early is often short, so it gets no fast loop, unless it is
/// a small search that goes far. A longer turn is copied in a nested loop alone, which runs anew
/// in each turn of the loop round it and so is likelier worth the code, or on lanes, where four
/// lines are one instruction. One that divides floats,
/// takes a root or rounds is not copied: that line is slow, so fewer tests of the counter save
/// little.
fn suits_partial(m: Measure, depth: u8, searches_far: bool, is_wide: bool) -> bool {
    let may_run_long = m.exits <= 1 || depth <= 1 || (searches_far && m.cost <= MAX_SEARCH_COST);
    let may_be_longer = (depth > 1 || is_wide) && !m.slow_float && copies_of(m.cost) > 1;
    let is_worth_code = m.cost <= MAX_PARTIAL_COST || may_be_longer;
    let probes = m.masks && m.ways_on >= PROBE_WAYS_ON;
    is_worth_code && m.exits <= MAX_EXITS && may_run_long && !probes
}

/// The measure with one exit, where each way round ends with the same test.
fn by_tests(f: &Func, a: &Analyses, t: &Tables, blocks: Run, head: Label, m: Measure) -> Measure
    requires { Good f.now × Blocks f.now t.now blocks × (head.id < BLOCKS) }
{
    let mut first = None;
    for k in 0..blocks.len {
        let b = t.members[(blocks.first + k) as usize];
        if let Term::Branch { test, yes, no } = f.blocks[b.id as usize].term {
            if leaves(f, a, head, yes) || leaves(f, a, head, no) {
                if first.is_some_and(|other| !same_test(other, test)) {
                    return m;
                }
                first = Some(test);
            }
        }
    }
    Measure {
        exits: m.exits.min(1),
        ways_on: m.ways_on.min(1),
        ..m
    }
}

/// Whether the run lists blocks of the function.
pub fn are_blocks(f: &Func, t: &Tables, blocks: Run) -> bool
    ensures { T result → Blocks f.now t.now blocks }
{
    if !run::within(blocks, MEMBERS) || blocks.len == 0 {
        return false;
    }
    for k in 0..blocks.len {
        if t.members[(blocks.first + k) as usize].id as usize >= f.nblocks {
            return false;
        }
    }
    true
}

/// Lists the blocks of the loop whose head is at position `from` of the order, as far as the table
/// has room.
fn list_blocks(a: &Analyses, t: &mut Tables, from: usize, len: u32) -> Run
    requires { (t.old.nmembers ≤ MEMBERS) × (from < a.now.graph.norder) × Linked a.now.graph }
    ensures { (t.new.nmembers ≤ MEMBERS) × (t.new.nplans ≡ t.old.nplans) }
{
    let head = a.graph.order[from];
    let first = t.nmembers;
    let mut i = from;
    while i < a.graph.norder && t.nmembers < MEMBERS && t.nmembers < first + len as usize {
        let b = a.graph.order[i];
        i += 1;
        if !a.loops.is_in(head, b) {
            continue;
        }
        t.members[t.nmembers] = b;
        t.nmembers += 1;
    }
    run::from(first, t.nmembers)
}

fn add_plan(t: &mut Tables, entry: Label, blocks: Run, copies: u32, guard: Guard, part: Part)
    requires { t.old.nplans < PLANS }
    ensures { (t.new.nplans ≡ t.old.nplans + 1) × (t.new.nmembers ≡ t.old.nmembers) }
{
    let plan = Plan {
        entry,
        blocks,
        copies,
        guard,
        part,
        sides: sides::NONE,
    };
    push_plan(t, plan);
}

fn push_plan(t: &mut Tables, plan: Plan)
    requires { t.old.nplans < PLANS }
    ensures { (t.new.nplans ≡ t.old.nplans + 1) × (t.new.nmembers ≡ t.old.nmembers) }
{
    t.plans[t.nplans] = plan;
    t.nplans += 1;
}

/// A loop whose turns are counted by running it may have this many blocks, since most fold away.
const MAX_RUN_BLOCKS: u32 = 48;

/// How many turns the listed loop takes, if running it tells and `expand` has no better way.
fn turns_run(
    f: &Func,
    a: &Analyses,
    t: &mut Tables,
    entry: Label,
    blocks: Run,
    kind: Unrolling,
) -> Option<u32>
    requires {
        Good f.now × Analyzed a.now f.now × Blocks f.now t.old blocks × (entry.id < f.now.nblocks)
    }
    ensures { (t.new.nplans ≡ t.old.nplans) × (t.new.nmembers ≡ t.old.nmembers) }
{
    let is_bulk = copies_or_fills(f, t, blocks);
    let is_alone = a.graph.npreds(entry) == 1;
    let trial = Trial {
        entry,
        above: is_alone.then_some(a.dom.idom[entry.id as usize]),
        blocks,
        most: MAX_FULL_COST,
    };
    let n = running::turns(f, &t.writer, &t.members, &mut t.running, trial)?;
    if n > MAX_MOVES && is_bulk {
        return None;
    }
    if waiting::waits(f, a, t, blocks, n, kind) {
        t.waited = true;
        return None;
    }
    Some(n)
}

/// Plans to unroll the loop fully, if running it counts its turns. Returns whether it did.
fn plan_by_running(f: &Func, a: &Analyses, t: &mut Tables, from: usize, kind: Unrolling) -> bool
    requires {
        Good f.now
        × Analyzed a.now f.now
        × (from < a.now.graph.norder)
        × (t.old.nplans < PLANS)
        × (t.old.nmembers ≤ MEMBERS)
    }
    ensures {
        (t.new.nplans ≤ t.old.nplans + 1)
        × (t.new.nmembers ≤ MEMBERS)
        × (result ≡ false → t.new.nplans ≡ t.old.nplans)
    }
{
    let head = a.graph.order[from];
    let m = t.measures[head.id as usize];
    let entry = a.dom.idom[head.id as usize];
    if entry.id as usize >= f.nblocks || m.holds_loop || m.blocks > MAX_RUN_BLOCKS {
        return false;
    }
    if successor(f, entry).id != head.id {
        return false;
    }
    let listed = t.nmembers;
    let blocks = list_blocks(a, t, from, m.blocks);
    if blocks.len == m.blocks && are_blocks(f, t, blocks) {
        if let Some(n) = turns_run(f, a, t, entry, blocks, kind) {
            add_plan(t, entry, blocks, n, Guard::None, Part::Whole);
            return true;
        }
    }
    t.nmembers = listed;
    false
}

/// The most blocks of a loop and the loop inside it that are unrolled together.
const MAX_NEST_BLOCKS: usize = 32;

/// Lists the blocks of the loop and of those inside it, or none if they are too many.
fn list_nest(a: &Analyses, t: &mut Tables, from: usize) -> Run
    requires {
        (t.old.nmembers ≤ MEMBERS)
        × (from < a.now.graph.norder)
        × Linked a.now.graph
        × Nest a.now.loops a.now.graph
        × Ends a.now.loops a.now.graph
    }
    ensures { (t.new.nmembers ≤ MEMBERS) × (t.new.nplans ≡ t.old.nplans) }
{
    let head = a.graph.order[from];
    let first = t.nmembers;
    let (mut i, end) = (from, a.loops.end(&a.graph, head));
    while i < end {
        let b = a.graph.order[i];
        if t.nmembers >= MEMBERS || t.nmembers - first >= MAX_NEST_BLOCKS {
            t.nmembers = first;
            return run::EMPTY;
        }
        t.members[t.nmembers] = b;
        t.nmembers += 1;
        i = a.next_in(head, i);
    }
    run::from(first, t.nmembers)
}

/// How many turns the listed nest takes, if running it tells and its divisors become constants.
fn turns_divided(f: &Func, t: &mut Tables, entry: Label, blocks: Run) -> Option<u32>
    requires { Good f.now × Blocks f.now t.old blocks × (entry.id < f.now.nblocks) }
    ensures { (t.new.nplans ≡ t.old.nplans) × (t.new.nmembers ≡ t.old.nmembers) }
{
    let trial = Trial {
        entry,
        above: None,
        blocks,
        most: MAX_FULL_COST,
    };
    let n = running::turns(f, &t.writer, &t.members, &mut t.running, trial)?;
    if t.running.divides && 1 < n && n <= running::MAX_DIVIDING_TRIPS {
        Some(n)
    } else {
        None
    }
}

/// Plans to unroll fully a loop that counts the turns of a loop inside it, or whose turns each
/// divide by another known number.
fn plan_nest(f: &Func, a: &Analyses, roles: &Roles, t: &mut Tables, from: usize)
    requires {
        Good f.now
        × Analyzed a.now f.now
        × (from < a.now.graph.norder)
        × (t.old.nplans < PLANS)
        × (t.old.nmembers ≤ MEMBERS)
    }
    ensures { (t.new.nplans ≤ t.old.nplans + 1) × (t.new.nmembers ≤ MEMBERS) }
{
    let head = a.graph.order[from];
    let entry = a.dom.idom[head.id as usize];
    if entry.id as usize >= f.nblocks || successor(f, entry).id != head.id {
        return;
    }
    let listed = t.nmembers;
    let blocks = list_nest(a, t, from);
    if are_blocks(f, t, blocks) {
        if let Some(n) = triangles::turns(f, a, roles, t, entry, blocks, MAX_FULL_COST) {
            t.nest = Within::Loop { head };
            return add_plan(t, entry, blocks, n, Guard::None, Part::Whole);
        }
        if let Some(n) = turns_divided(f, t, entry, blocks) {
            t.nest = Within::Loop { head };
            return add_plan(t, entry, blocks, n, Guard::None, Part::Whole);
        }
    }
    t.nmembers = listed;
}

/// Whether the block lies in the last nest that was planned, which copies it.
fn is_in_nest(a: &Analyses, t: &Tables, b: Label) -> bool
    requires { Linked a.now.graph × Nest a.now.loops a.now.graph × InOrder a.now.graph b.id }
{
    match t.nest {
        Within::None => false,
        Within::Loop { head } => a.loops.contains(&a.graph, head, b),
    }
}

pub fn has_lanes(f: &Func, insts: Run) -> bool
    requires { insts.first + insts.len ≤ INSTS }
{
    for row in insts.first..insts.first + insts.len {
        if shows_vector(&f.insts[row as usize]) {
            return true;
        }
    }
    false
}

/// Whether the next loop out calls. The addresses and numbers that the unrolled turns read would
/// move before that loop and be live across the call.
fn calls_around(f: &Func, a: &Analyses, head: Label) -> bool
    requires { Good f.now × Analyzed a.now f.now × (head.id < f.now.nblocks) }
{
    let Within::Loop { head: outer } = a.loops.parent_loop[head.id as usize] else {
        return false;
    };
    let (from, to) = waiting::near(a, head);
    for i in from..to {
        let block = a.graph.order[i];
        let insts = f.blocks[block.id as usize].insts;
        if a.loops.contains(&a.graph, outer, block)
            && run::within(insts, INSTS)
            && has_call(f, insts)
        {
            return true;
        }
    }
    false
}

fn is_wide(f: &Func, a: &Analyses, head: Label) -> bool
    requires { Good f.now × Analyzed a.now f.now × (head.id < f.now.nblocks) }
{
    let insts = f.blocks[head.id as usize].insts;
    run::within(insts, INSTS) && has_lanes(f, insts) && !calls_around(f, a, head)
}

fn least_trips(f: &Func, head: Label) -> u64
    requires { Good f.now × (head.id < f.now.nblocks) }
{
    let insts = f.blocks[head.id as usize].insts;
    if run::within(insts, INSTS) && (has_lanes(f, insts) || items::multiplies_floats(f, insts)) {
        MIN_WIDE_TRIPS
    } else {
        MIN_PARTIAL_TRIPS
    }
}

fn plan_loop(f: &Func, a: &Analyses, roles: &Roles, t: &mut Tables, from: usize, kind: Unrolling)
    requires {
        Good f.now
        × Analyzed a.now f.now
        × (from < a.now.graph.norder)
        × (t.old.nplans < PLANS)
        × (t.old.nmembers ≤ MEMBERS)
    }
    ensures { (t.new.nplans ≤ t.old.nplans + 1) × (t.new.nmembers ≤ MEMBERS) }
{
    let head = a.graph.order[from];
    if is_in_nest(a, t, head) {
        return;
    }
    if kind == Unrolling::Wide && !is_wide(f, a, head) {
        return;
    }
    if kind != Unrolling::Partial && t.widened && waiting::stands_by(f, a, head) {
        return;
    }
    if waiting::backs_copy(f, a, head) {
        return;
    }
    if !kind.is_fast() && t.measures[head.id as usize].holds_loop {
        return plan_nest(f, a, roles, t, from);
    }
    if !kind.is_fast() && plan_by_running(f, a, t, from, kind) {
        return;
    }
    plan_by_count(f, a, roles, t, from, kind);
}

fn plan_by_count(
    f: &Func,
    a: &Analyses,
    roles: &Roles,
    t: &mut Tables,
    from: usize,
    kind: Unrolling,
)
    requires {
        Good f.now
        × Analyzed a.now f.now
        × (from < a.now.graph.norder)
        × (t.old.nplans < PLANS)
        × (t.old.nmembers ≤ MEMBERS)
    }
    ensures { (t.new.nplans ≤ t.old.nplans + 1) × (t.new.nmembers ≤ MEMBERS) }
{
    let head = a.graph.order[from];
    let m = t.measures[head.id as usize];
    let entry = a.dom.idom[head.id as usize];
    if entry.id as usize >= f.nblocks {
        return;
    }
    let Term::Jump { to } = f.blocks[entry.id as usize].term else {
        return;
    };
    if to.id != head.id || m.cost > MAX_FULL_COST || m.blocks as usize > MAX_BLOCKS {
        return;
    }
    let blocks = list_blocks(a, t, from, m.blocks);
    if blocks.len < m.blocks || !are_blocks(f, t, blocks) {
        return;
    }
    let Some(count) = count_of(f, a, roles, t, blocks) else {
        return;
    };
    let n = trip_count(f, t, entry, count);
    if n > MAX_MOVES && copies_or_fills(f, t, blocks) {
        return;
    }
    if waiting::waits(f, a, t, blocks, n, kind) {
        t.waited = true;
        return;
    }
    if n <= MAX_TRIPS && t.widened && waiting::stands_by(f, a, head) {
        return;
    }
    if kind == Unrolling::Partial && waiting::follows_twin(f, a, t, blocks) {
        return;
    }
    let turn = Turn {
        f,
        a,
        roles,
        blocks,
    };
    if kind == Unrolling::Partial && n > 2 * UNROLL_FACTOR {
        if let Some(plan) = sides::plan(turn, t, entry, m, count) {
            return push_plan(t, plan);
        }
    }
    match kind {
        Unrolling::Early | Unrolling::Full | Unrolling::Wide => {
            let is_short = n <= MAX_TRIPS || (n <= MAX_COPIES && gathers_bits(f, t, blocks));
            if is_short && word::mul(n as u64, m.cost as u64) <= MAX_FULL_COST as u64 {
                add_plan(t, entry, blocks, n, Guard::None, Part::Whole);
                t.went_apart |= !is_imm(count.bound);
            }
        }
        Unrolling::Periods => {
            if let Some(plan) = periods::plan(turn, t, entry, m, count) {
                push_plan(t, plan);
            }
        }
        Unrolling::Partial => {
            if n > 2 * UNROLL_FACTOR
                && !only_copies(f, t, blocks)
                && !waiting::works_on_rows(f, t, blocks)
                && (is_wide(f, a, head) || !waiting::suits_packs(f, roles, head))
                && suits_partial(
                    by_tests(f, a, t, blocks, head, m),
                    a.loops.depth[head.id as usize],
                    searches_far(f, a, roles, t, entry, blocks, count),
                    is_wide(f, a, head),
                )
            {
                let copies = copies_of(m.cost);
                let guard = guard_from(f, t, count, copies, least_trips(f, head));
                if let Guard::None = guard {
                    return;
                }
                add_plan(t, entry, blocks, copies, guard, Part::Whole);
            }
        }
    }
}

/// Gives guards to the last plan, which copies every turn of the loop at `head`, if that is an
/// inner loop and this search is not for fast loops.
fn guard_whole(f: &Func, a: &Analyses, roles: &Roles, t: &mut Tables, head: Label, kind: Unrolling)
    requires { Good f.now × (0 < t.old.nplans) × (t.old.nplans ≤ PLANS) × (head.id < BLOCKS) }
    ensures { (t.new.nplans ≡ t.old.nplans) × (t.new.nmembers ≡ t.old.nmembers) }
{
    let m = t.measures[head.id as usize];
    if kind.is_fast() || m.holds_loop || a.loops.depth[head.id as usize] < 2 {
        return;
    }
    let plan = t.plans[t.nplans - 1];
    if plan.entry.id as usize >= f.nblocks || !are_blocks(f, t, plan.blocks) {
        return;
    }
    let turn = Turn {
        f,
        a,
        roles,
        blocks: plan.blocks,
    };
    let found = turn.as_long(t, &plan, m);
    t.plans[t.nplans - 1].sides = found;
    t.guards_whole |= found.len > 0;
}

fn part_of(a: &Analyses, t: &Tables, way: Run) -> Part
    requires { Rows t.now way }
{
    for k in 1..way.len {
        if a.graph.npreds(t.members[(way.first + k) as usize]) != 1 {
            return Part::Way;
        }
    }
    Part::LoneWay
}

/// Plans the usual way round a loop that has two blocks or more besides. `suits_partial` judges
/// whole loops, so it is not asked. Only `Below` serves: the gate of `Fixed` has no arm for the old
/// loop, and `Above` replaces the end of `entry`, which here may be any block above the head.
fn plan_way(f: &Func, a: &Analyses, roles: &Roles, t: &mut Tables, head: Label)
    requires {
        Good f.now × (head.id < f.now.nblocks) × (t.old.nplans < PLANS) × (t.old.nmembers ≤ MEMBERS)
    }
    ensures { (t.new.nplans ≤ t.old.nplans + 1) × (t.new.nmembers ≤ MEMBERS) }
{
    let entry = a.dom.idom[head.id as usize];
    if entry.id as usize >= f.nblocks || t.nmembers + MAX_BLOCKS > MEMBERS {
        return;
    }
    let Some(way) = ways::usual(f, a, t, head, t.nmembers) else {
        return;
    };
    if way.len + 2 > t.measures[head.id as usize].blocks || !are_blocks(f, t, way) {
        return;
    }
    t.way = way;
    if let Some(count) = count_of(f, a, roles, t, way) {
        let guard = guard_for(f, t, count, UNROLL_FACTOR);
        if let Guard::Below { .. } = guard {
            t.nmembers += way.len as usize;
            let part = part_of(a, t, way);
            add_plan(t, entry, way, UNROLL_FACTOR, guard, part);
        }
    }
    t.way = run::EMPTY;
}

pub fn search(f: &Func, a: &Analyses, roles: &Roles, t: &mut Tables, kind: Unrolling)
    requires { Good f.now × Analyzed a.now f.now }
    ensures { t.new.nplans ≤ PLANS }
{
    measure_loops(f, a, t);
    note_writers(f, t);
    t.nplans = 0;
    t.nmembers = 0;
    t.waited &= kind == Unrolling::Periods;
    (t.guards_whole, t.went_apart) = (false, false);
    t.nest = Within::None;
    let mut i = 1;
    while i < a.graph.norder && t.nplans < PLANS && t.grown / 2 <= t.allowed {
        let from = i;
        i += 1;
        if !a.loops.is_head[a.graph.order[from].id as usize] {
            continue;
        }
        if yields(a, t, a.graph.order[from], kind) {
            continue;
        }
        let (plans, members) = (t.nplans, t.nmembers);
        plan_loop(f, a, roles, t, from, kind);
        if t.nplans > plans {
            guard_whole(f, a, roles, t, a.graph.order[from], kind);
            note_growth(t, a.graph.order[from]);
            continue;
        }
        t.nmembers = members;
        if kind == Unrolling::Partial {
            plan_way(f, a, roles, t, a.graph.order[from]);
        }
    }
}
