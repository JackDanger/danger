// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Copies a loop that tests `base + counter` against values that it keeps, or for a carry, on ways
//! that stop the program. The copy runs while the counter stays within a limit, and tests before it
//! say that the limit passes each test, so that the next walk decides them
//! (`walk::deciding::sums`). A turn past the limit goes to the old loop.

mod small;
pub mod write;

ghost { from Rattle.mid.specs.TheConstants use REGS };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.TheConstants use unroll-limits-ROOMS as ROOMS };
ghost { from Rattle.simplify.specs.Bounds.Unrolling use Turns };
ghost { from Rattle.simplify.specs.View use Analyzed };

use crate::analyses::Analyses;
use crate::blocks::{in_order, input_from};
use crate::branches::copies::may_grow;
use crate::unroll::count::{is_negative, sum_of};
use crate::unroll::counted::Tables;
use crate::unroll::measure::def;
use crate::unroll::peel::{Loop, code_in};
use crate::unroll::states::entry_of;
use crate::unroll::unswitch::{Writers, is_entered_by_jump, is_innermost, keeps};
use ids::{Label, Run};
use machine::{Size, Width};
use mid::{BinOp, Cond, Func, Inst, Operand, REGS, Reg, Term, Test, UnOp};
use mid_func::operand::{is_imm, reg, same};
use support::{run, word};

/// The most blocks and instructions of a loop that is copied.
const MAX_COST: u32 = 160;

/// The most tests that leave a loop.
const WANTS: usize = 12;

/// The fewest tests that pay for the copy and for the test of the limit in each turn.
const MIN_GAINS: u32 = 3;

/// A search of this many blocks and instructions gains from each test that it loses.
const SEARCH_COST: u32 = 24;

/// The counter, and how far it goes: below `limit` if it rises, and else at most to it.
#[derive(Clone, Copy)]
struct Counter {
    phi: Reg,
    read: Reg,
    limit: Operand,
    rises: bool,
}

/// What the counter, with a number added, has to stay within.
#[derive(Clone, Copy)]
enum Room {
    Value { of: Reg },
    /// `end - base`.
    Rest { end: Reg, base: Reg },
    /// `not base`.
    Flipped { base: Reg },
}

#[derive(Clone, Copy)]
enum Want {
    None,
    /// The outcome of a test of values that the loop keeps.
    Kept { test: Test, holds: bool },
    /// The limit lies at most at the room, or below it.
    Within { room: Room, below: bool },
}

#[derive(Clone, Copy)]
struct Plan {
    entry: Label,
    head: Label,
    /// The first register of the rooms, one for each want.
    rooms: u32,
    /// The first of the empty blocks on the way in: two for each want, one for the test of a short
    /// run, and the loop's front.
    steps: u32,
    counter: Counter,
    wants: [Want; WANTS],
    len: usize,
    /// How many tests the copy loses.
    gains: u32,
    /// The copy gains little in a turn, so it is for longer runs alone.
    waits: bool,
}

impl Plan {
    /// Returns whether it was a want, and had room.
    fn add(&mut self, want: Want) -> bool {
        if matches!(want, Want::None) || self.len >= WANTS {
            return false;
        }
        self.wants[self.len] = want;
        self.len += 1;
        true
    }

    fn add_needs(&mut self, small: &small::Small) {
        for k in 0..small::LEAVES + 1 {
            self.add(small.want(k));
        }
    }
}

/// The most loops of a function that are copied.
const PLANS: usize = 8;

/// The most registers that the plans add.
pub const ROOMS: usize = PLANS * WANTS;

/// The empty blocks of a plan.
const STEPS: usize = 2 * WANTS + 2;

#[derive(Drop)]
pub struct Plans {
    all: [Option<Plan>; PLANS],
}

#[derive(Drop)]
pub struct Sight<'a> {
    pub writers: Writers<'a>,
    pub rows: &'a Tables,
}

fn int(cond: Cond, lhs: Operand, rhs: Operand) -> Test {
    let w = Width::W64;
    Test::Int { cond, w, lhs, rhs }
}

fn is_kept(turns: &Loop, s: &Sight, a: Operand) -> bool
    requires { Turns turns.now }
{
    match a {
        Operand::Reg { reg } if reg.id as usize >= REGS => false,
        _ => keeps(turns, &s.writers, a),
    }
}

fn has(turns: &Loop, b: Label) -> bool
    requires { Turns turns.now }
{
    in_order(&turns.analyses.graph, b) && turns.has(b)
}

fn stops(f: &Func, b: Label) -> bool
    requires { Good f.now }
{
    (b.id as usize) < f.nblocks && matches!(f.blocks[b.id as usize].term, Term::Stuck)
}

/// `low < high` or `low <= high`, which holds where the turn goes on.
#[derive(Clone, Copy)]
struct Order {
    low: Operand,
    high: Operand,
    strict: bool,
}

fn order_of(test: Test, holds: bool) -> Option<Order> {
    let Test::Int {
        cond,
        w: Width::W64,
        lhs,
        rhs,
    } = test
    else {
        return None;
    };
    let (low, high, strict) = match (cond, holds) {
        (Cond::Ult, true) | (Cond::Uge, false) => (lhs, rhs, true),
        (Cond::Ule, true) | (Cond::Ugt, false) => (lhs, rhs, false),
        (Cond::Ugt, true) | (Cond::Ule, false) => (rhs, lhs, true),
        (Cond::Uge, true) | (Cond::Ult, false) => (rhs, lhs, false),
        _ => return None,
    };
    Some(Order { low, high, strict })
}

/// How far the value may lie past the limit, if it is the counter and a number.
fn past_limit(f: &Func, rows: &Tables, c: Counter, r: Reg) -> Option<i32>
    requires { Good f.now }
{
    let less = if c.rises { 1 } else { 0 };
    if r.id == c.read.id {
        return Some(0 - less);
    }
    let sum = sum_of(f, rows, r);
    if sum.base.id == c.read.id {
        i32::try_from(word::signed(sum.by)).ok()?.checked_sub(less)
    } else {
        None
    }
}

fn within(room: Room, past: i32) -> Want {
    if past > 1 {
        return Want::None;
    }
    let below = past == 1;
    Want::Within { room, below }
}

/// The register that the loop keeps, and how far the other may lie past the limit.
fn parts(turns: &Loop, s: &Sight, c: Counter, sum: Reg) -> Option<(Reg, i32)>
    requires { Turns turns.now }
{
    let Inst::Bin {
        op: BinOp::Add,
        s: Size::S64,
        lhs: Operand::Reg { reg: x },
        rhs: Operand::Reg { reg: y },
        ..
    } = def(turns.f, s.rows, sum)
    else {
        return None;
    };
    if is_kept(turns, s, reg(x)) {
        return Some((x, past_limit(turns.f, s.rows, c, y)?));
    }
    if is_kept(turns, s, reg(y)) {
        return Some((y, past_limit(turns.f, s.rows, c, x)?));
    }
    None
}

fn want_of(turns: &Loop, s: &Sight, c: Counter, test: Test, holds: bool) -> Want
    requires { Turns turns.now }
{
    let Some(order) = order_of(test, holds) else {
        return kept(turns, s, test, holds);
    };
    let (Operand::Reg { reg: low }, Operand::Reg { reg: high }) = (order.low, order.high) else {
        return kept(turns, s, test, holds);
    };
    let more = order.strict as i32;
    if is_kept(turns, s, order.high) {
        if let Some(past) = past_limit(turns.f, s.rows, c, low) {
            return within(Room::Value { of: high }, past.saturating_add(more));
        }
        let moved = sum_of(turns.f, s.rows, low);
        if let Some((base, past)) = parts(turns, s, c, moved.base) {
            if order.strict {
                let by = i32::try_from(word::signed(moved.by)).unwrap_or(i32::MAX);
                let past = past.saturating_add(by).saturating_add(1);
                return within(Room::Rest { end: high, base }, past);
            }
        }
    }
    if let Inst::Un {
        op: UnOp::Not,
        s: Size::S64,
        src,
        ..
    } = def(turns.f, s.rows, high)
    {
        if let Some(past) = past_limit(turns.f, s.rows, c, src) {
            if is_kept(turns, s, order.low) {
                return within(Room::Flipped { base: low }, past.saturating_add(more));
            }
        }
    }
    if let Some((base, past)) = parts(turns, s, c, high) {
        let is_part = low.id == base.id || past_limit(turns.f, s.rows, c, low).is_some();
        if !order.strict && is_part {
            return within(Room::Flipped { base }, past);
        }
    }
    kept(turns, s, test, holds)
}

fn kept(turns: &Loop, s: &Sight, test: Test, holds: bool) -> Want
    requires { Turns turns.now }
{
    match test {
        Test::Int { lhs, rhs, .. } if is_kept(turns, s, lhs) && is_kept(turns, s, rhs) => {
            Want::Kept { test, holds }
        }
        _ => Want::None,
    }
}

/// The want of a test that ends the loop, if it is of a value other than the limit.
fn other_end(c: Counter, want: Want) -> Want {
    match want {
        Want::Within {
            room: Room::Value { of },
            ..
        } if !same(reg(of), c.limit) => want,
        _ => Want::None,
    }
}

/// The most tests of a loop that is copied.
const ENDS: usize = 32;

/// The most blocks of such a loop.
const RUNS: usize = 48;

/// The ends of the loop's blocks that test, and then ends that don't.
#[derive(Drop)]
struct Ends {
    all: [Term; ENDS],
    /// The rows of each block.
    rows: [Run; RUNS],
    /// The loop is short, and only reads.
    searches: bool,
    /// The loop is short.
    is_short: bool,
    /// It is short, and may stop for what it loads, so `chain` doesn't take it.
    checks: bool,
}

fn only_reads(f: &Func, insts: Run) -> bool {
    let reads = |inst: &Inst| !matches!(*inst, Inst::Store { .. } | Inst::Call { .. });
    let rows = f.insts.iter().skip(insts.first as usize);
    rows.take(insts.len as usize).all(reads)
}

/// The ends, if the loop is small enough to copy.
fn ends_of(turns: &Loop) -> Option<Ends>
    requires { Turns turns.now }
{
    let g = &turns.analyses.graph;
    let mut ends = Ends {
        all: [Term::Stuck; ENDS],
        rows: [run::EMPTY; RUNS],
        searches: true,
        is_short: true,
        checks: false,
    };
    let (mut len, mut blocks, mut cost) = (0, 0, 0u32);
    let (mut i, end) = (turns.first(), turns.end());
    while i < end {
        let block = &turns.f.blocks[g.order[i].id as usize];
        cost = cost
            .saturating_add(code_in(turns.f, block.insts))
            .saturating_add(1);
        if cost > MAX_COST || len >= ENDS || blocks >= RUNS {
            return None;
        }
        ends.rows[blocks] = block.insts;
        ends.searches &= cost <= SEARCH_COST && only_reads(turns.f, block.insts);
        ends.is_short &= cost <= SEARCH_COST;
        blocks += 1;
        if matches!(block.term, Term::Branch { .. }) {
            ends.all[len] = block.term;
            len += 1;
        }
        i = turns.after(i);
    }
    Some(ends)
}

/// Which way the phi steps, if each way round adds a number of that sign.
fn rises(turns: &Loop, s: &Sight, phi: Reg, read: Reg) -> Option<bool>
    requires { Turns turns.now }
{
    let g = &turns.analyses.graph;
    let mut found = None;
    for k in 0..g.npreds(turns.head) {
        let from = g.pred(turns.head, k);
        if has(turns, from) {
            let Operand::Reg { reg: next } = input_from(turns.f, from, phi)? else {
                return None;
            };
            let sum = sum_of(turns.f, s.rows, next);
            let up = !is_negative(sum.by);
            if sum.base.id != read.id || sum.by == 0 || found == Some(!up) {
                return None;
            }
            found = Some(up);
        }
    }
    found
}

/// The value at which the end leaves the loop, if it tests the counter so.
fn bound_at(turns: &Loop, s: &Sight, read: Reg, end: Term, searches: bool) -> Option<Operand>
    requires { Turns turns.now }
{
    let Term::Branch { test, yes, no } = end else {
        return None;
    };
    let Test::Int {
        cond,
        w: Width::W64,
        lhs: Operand::Reg { reg: next },
        rhs,
    } = test
    else {
        return None;
    };
    let (on, out) = match cond {
        Cond::Ult | Cond::Ne => (yes, no),
        Cond::Uge if searches && no.id == turns.head.id => (no, yes),
        _ => return None,
    };
    if !has(turns, on) || has(turns, out) || stops(turns.f, out) || !is_kept(turns, s, rhs) {
        return None;
    }
    let counts = next.id == read.id || sum_of(turns.f, s.rows, next).base.id == read.id;
    counts.then_some(rhs)
}

/// What ends a counter that rises.
fn bound(turns: &Loop, s: &Sight, ends: &Ends, read: Reg) -> Option<Operand>
    requires { Turns turns.now }
{
    for k in 0..ENDS {
        let found = bound_at(turns, s, read, ends.all[k], ends.searches || ends.checks);
        if found.is_some() {
            return found;
        }
    }
    None
}

fn counter_of(turns: &Loop, s: &Sight, ends: &Ends, phi: Reg, read: Reg) -> Option<Counter>
    requires { Turns turns.now }
{
    let rises = rises(turns, s, phi, read)?;
    let limit = if rises {
        bound(turns, s, ends, read)?
    } else {
        input_from(turns.f, entry_of(turns)?, phi)?
    };
    Some(Counter {
        phi,
        read,
        limit,
        rises,
    })
}

/// How many lines are followed back to a load.
const MAX_BACK: u32 = 6;

/// Whether the value comes from a load in the loop, by the first operands that the loop changes.
fn is_loaded(turns: &Loop, s: &Sight, value: Operand) -> bool
    requires { Turns turns.now }
{
    let mut at = value;
    for step in 0..MAX_BACK {
        let Operand::Reg { reg: r } = at else {
            return false;
        };
        if is_kept(turns, s, at) {
            return false;
        }
        at = match def(turns.f, s.rows, r) {
            Inst::Load { .. } => return true,
            Inst::Bin { lhs, rhs, .. } if is_kept(turns, s, lhs) => rhs,
            Inst::Bin { lhs, .. } => lhs,
            Inst::Set {
                test: Test::Int { lhs, .. },
                ..
            } => lhs,
            Inst::Zext { src, .. } | Inst::Sext { src, .. } | Inst::Un { src, .. } => reg(src),
            _ => return false,
        };
    }
    false
}

fn checks_loads(turns: &Loop, s: &Sight, ends: &Ends) -> bool
    requires { Turns turns.now }
{
    for k in 0..ENDS {
        if let Term::Branch {
            test: Test::Int { lhs, rhs, .. },
            yes,
            no,
        } = ends.all[k]
            && (stops(turns.f, yes) || stops(turns.f, no))
            && (is_loaded(turns, s, lhs) || is_loaded(turns, s, rhs))
        {
            return true;
        }
    }
    false
}

/// The plan, if a select goes, or some test of data stays. Else `chain` takes the loop.
fn plan_for(turns: &Loop, s: &Sight, ends: &Ends, counter: Counter) -> Option<Plan>
    requires { Turns turns.now }
{
    let mut plan = Plan {
        entry: turns.analyses.dom.idom[turns.head.id as usize],
        head: turns.head,
        rooms: 0,
        steps: 0,
        counter,
        wants: [Want::None; WANTS],
        len: 0,
        gains: 0,
        waits: false,
    };
    let mut wide = small::ranges(turns, s, ends, counter, small::SUMMAND);
    let mut small = small::ranges(turns, s, ends, counter, small::FACTOR);
    let (mut stay, mut narrow, mut forks, mut scales) = (0u32, 0u32, false, false);
    let mut parts = false;
    let checks = ends.checks && !is_imm(counter.limit);
    for k in 0..ENDS {
        if let Term::Branch { test, yes, no } = ends.all[k] {
            let holds = stops(turns.f, no);
            let may_stop = holds || stops(turns.f, yes);
            let gain = small::gain(turns, s, test);
            scales |= may_stop && !matches!(gain, Want::None);
            let want = if may_stop && !matches!(gain, Want::None) {
                gain
            } else if may_stop {
                want_of(turns, s, counter, test, holds)
            } else if (ends.searches || checks) && has(turns, yes) != has(turns, no) {
                other_end(counter, want_of(turns, s, counter, test, has(turns, yes)))
            } else {
                Want::None
            };
            if plan.add(want) || (may_stop && wide.decides(turns, s, test, holds)) {
                plan.gains = plan.gains.saturating_add(1);
            } else if may_stop && small.decides(turns, s, test, holds) {
                narrow = narrow.saturating_add(1);
            } else {
                stay = stay.saturating_add(1);
                parts |= has(turns, yes) && has(turns, no);
                forks |= may_stop || parts;
            }
        }
    }
    plan.add_needs(&wide);
    // The lower bound sends more runs to the old loop, so it is asked only where it must be.
    let least = if (ends.searches && !forks || checks && !parts) && stay > 1 {
        1
    } else if ends.is_short && !parts && stay == 2 {
        2
    } else {
        MIN_GAINS
    };
    let left = stay.saturating_add(narrow);
    let pays = wide.signs > 0 || (plan.gains >= least && left > 1) || (scales && left <= 1);
    if pays && small.signs <= wide.signs {
        plan.waits = wide.signs == 0 && plan.gains < MIN_GAINS;
        return Some(plan);
    }
    plan.add_needs(&small);
    plan.gains = plan.gains.saturating_add(narrow);
    if small.signs > 0 || (plan.gains >= MIN_GAINS && stay > 1) {
        Some(plan)
    } else {
        None
    }
}

/// The plan for the phi that the line reads.
fn plan_at(turns: &Loop, s: &Sight, ends: &Ends, line: Inst) -> Option<Plan>
    requires { Turns turns.now }
{
    let Inst::Move {
        dst: read,
        src: Operand::Reg { reg: phi },
    } = line
    else {
        return None;
    };
    if phi.id as usize >= REGS || !s.writers.roles.is_phi(phi) {
        return None;
    }
    plan_for(turns, s, ends, counter_of(turns, s, ends, phi, read)?)
}

fn plan_of(turns: &Loop, s: &Sight) -> Option<Plan>
    requires { Turns turns.now }
{
    if !is_innermost(turns) {
        return None;
    }
    let mut ends = ends_of(turns)?;
    ends.checks = ends.is_short && checks_loads(turns, s, &ends);
    let insts = turns.f.blocks[turns.head.id as usize].insts;
    let mut best: Option<Plan> = None;
    for row in insts.first..insts.first + insts.len {
        if let Some(plan) = plan_at(turns, s, &ends, turns.f.insts[row as usize]) {
            if best.is_none_or(|other| other.gains < plan.gains) {
                best = Some(plan);
            }
        }
    }
    best
}

fn plan_below(f: &Func, a: &Analyses, s: &Sight, b: Label) -> Option<Plan>
    requires { Good f.now × Analyzed a.now f.now × (b.id < f.now.nblocks) }
{
    let Term::Jump { to: head } = f.blocks[b.id as usize].term else {
        return None;
    };
    if !in_order(&a.graph, head) || !is_entered_by_jump(f, a, head) {
        return None;
    }
    if a.dom.idom[head.id as usize].id != b.id {
        return None;
    }
    let turns = Loop {
        f,
        analyses: a,
        head,
    };
    plan_of(&turns, s)
}

/// The plans for the function's loops.
pub fn search(f: &Func, a: &Analyses, s: &Sight) -> Option<Plans>
    requires { Good f.now × Analyzed a.now f.now × (f.now.nregs + ROOMS ≤ REGS) }
{
    if !may_grow(f) {
        return None;
    }
    let mut plans = Plans { all: [None; PLANS] };
    let mut len = 0;
    for k in 0..f.nblocks {
        if len < PLANS {
            if let Some(plan) = plan_below(f, a, s, Label { id: k as u32 }) {
                plans.all[len] = Some(Plan {
                    rooms: (f.nregs + len * WANTS) as u32,
                    steps: (f.nblocks + len * STEPS) as u32,
                    ..plan
                });
                len += 1;
            }
        }
    }
    if len > 0 { Some(plans) } else { None }
}
