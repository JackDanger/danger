// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The wide loop: the tests before it, its turn, and the way back to the old loop.

pub mod apart;
pub mod gain;
mod known;
mod laps;
mod moves;
mod planning;
mod restoring;
mod seeks;
mod skip;
mod tail;
pub mod guards;

ghost { from Rattle.expand_theory.specs.Running use Begun, LeavesBy, Tabled };
ghost { from Rattle.lower_build.specs.Emits use Whole };
ghost { from Rattle.mid.specs.Graph use jump };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.Shape use Shaped };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost { from Rattle.vector.specs.Turns.Bounds use Filled, Hands, Listed, Shapely };
ghost { from Rattle.vector.specs.Groups use Ready as IsReady, Steady, fixed_of, out_of, regs_of };
ghost { from Rattle.vector.specs.Turns.Moment use scene_of };
ghost { from Rattle.vector.specs.Turns.Ranged use RangesOk, Spares, Starting, Way as Ways };
ghost { from Rattle.vector.specs.Readers use Noted, old_of };
ghost { from Rattle.vector.specs.Turns.Roles use Idems, SumsFew };
ghost {
  from Rattle.vector.specs.Sizes use PlanSized, RangesSized, RolesSized, TablesSized, WidthsSized
};
ghost { from Rattle.vector.specs.Sums use Blank };
ghost { from Rattle.vector.specs.View use Found, InTable };
ghost {
  from Rattle.vector.specs.Wide use
    Beginning, Begins, CloseLoop, CountOf, Entering, FoundWay, Left, NoStores, OpenLoop, Plain,
    Restorable, TailOk, Tested, Three, Tried, Turns, Under, Way, Written, left_of, scene_for, try_at
};
ghost { from Rattle.vector_theory.specs.Guards use Gives };
ghost { from native.List use get_or };

use crate::body::Body;
use crate::groups::Emitter;
use crate::ranges::{Trip, require};
use crate::roles::{Fold, Role, SUMS};
use crate::sums::Held;
use crate::sums::totals::WORDS;
use crate::turn::{ROWS, Turn};
use crate::{Plan, Tables, hold, sums, turn};
use apart::require_apart;
use expand::emit::{bin, bin_to, branch, into_new, test};
use gain::{is_left, least_wide_turns, may_gain};
use ids::{Class, Label};
use machine::{Size, Width};
use mid::{BinOp, Cond, Func, Inst, LaneSet, Operand, Reg, Term};
use mid_func::build;
use mid_func::operand::{imm, reg};
use planning::prepare;
use restoring::{Final, restore, totals};
pub use laps::some_join_tests;
use support::word;
use guards::{require_count, require_picks, require_small, require_starts};

/// Turns run together until the widest value fills this many bytes. `turns_at_once` has the
/// exceptions.
const BYTES: u32 = 32;

/// What a register that the turn does not write is taken to be at most, in the order tried, but
/// that `try_lanes` swaps the first and the last where `seem_halves` says so. `u64::MAX` needs no
/// test. With 0x101 a product with a byte fits 16 bits, `MulAdd` takes 0x7fff, and
/// with 0xffff a register fits a lane of 16 bits.
const GUESSES: [u64; 4] = [u64::MAX, 0x101, 0x7fff, 0xffff];

/// The counter in the first turn, and its step, which is 1 or -1.
#[derive(Clone, Copy)]
pub struct Count {
    pub first: Reg,
    pub end: Reg,
    pub way: u64,
}

/// Whether a counter that steps by `way` stops where the test fails.
fn suits(cond: Cond, way: u64) -> bool
    ensures { result ≡ true → Way cond way }
{
    match cond {
        Cond::Ult | Cond::Slt => way == 1,
        Cond::Ugt | Cond::Sgt => way == u64::MAX,
        Cond::Ne => way == 1 || way == u64::MAX,
        _ => false,
    }
}

fn count_of(f: &Func, t: &Turn, p: &Plan, out: &mut Func) -> Option<Count>
    requires { InTable f.now t.now × Sized out.old }
    ensures { Sized out.new × CountOf f.now t.now p.now.roles out.old out.new result }
{
    let Role::Step {
        start: Operand::Reg { reg: first },
        by: way,
    } = p.roles.role(f, t, reg(t.count))
    else {
        return None;
    };
    let Role::Step { start: last, by: 0 } = p.roles.role(f, t, t.end) else {
        return None;
    };
    if !suits(t.cond, way) {
        return None;
    }
    let src = into_new(out, last);
    let end = build::fresh(out, Class::Int);
    let cut = Inst::Zext {
        from: t.w,
        dst: end,
        src,
    };
    build::push(out, cut);
    Some(Count { first, end, way })
}

/// The block of tests, the counter, and how many turns the loop takes in all.
#[derive(Clone, Copy)]
pub struct Try {
    pub tests: Label,
    pub count: Count,
    pub all: Reg,
    /// The way that the addresses go, 1 or -1.
    pub way: u64,
}

impl Try {
    /// The same try, from another block.
    fn at(self, tests: Label) -> Try
        ensures { result ≡ try_at self tests }
    {
        Try {
            tests,
            count: self.count,
            all: self.all,
            way: self.way,
        }
    }
}

/// The blocks and the registers of a wide loop. It ends when `done` reaches `limit` or, if it laps,
/// when the next count reaches `all`.
#[derive(Clone, Copy)]
struct Wide {
    top: Label,
    after: Label,
    done: Reg,
    limit: Reg,
    trip: Trip,
    /// The last wide turn starts early enough to end with the loop, so it may run some turns again.
    laps: bool,
    /// Short runs are left to a loop that laps.
    long: bool,
    /// One more wide turn follows the loop, in its own block.
    has_tail: bool,
    tail: Label,
    /// Where the ways out of the loop meet: the block after it, if no turn follows.
    join: Label,
}

/// The order of a sum that is the lesser or greater of words. No one line picks those, and a turn
/// waits long for the one before, so several registers take turns side by side.
fn order_of_words(p: &Plan) -> Option<Cond>
    requires { RolesSized p.now.roles }
{
    for nth in 0..SUMS {
        if nth < p.roles.nsums && p.widths.narrowest == Width::W64 {
            let sum = p.roles.sums[nth];
            if let Fold::Picks { order, .. } = sum.fold {
                return Some(order);
            }
        }
    }
    None
}

/// How many turns run together: a loop that only tests bytes fills the words of a sum, or one word
/// if it is short. In any other the widest work fills `BYTES`, or less in a loop that seems short,
/// and the narrowest at least a word, or two words where there is a sum or an item of three lanes.
/// A short search takes one word.
fn turns_at_once(f: &Func, t: &Turn, p: &Plan, most: Option<u64>, long: bool) -> u32
    requires {
        Found f.now t.now
        × Shapely p.now.bounds
        × Filled p.now.bounds f.now t.now
        × RolesSized p.now.roles
        × RangesSized p.now.ranges
        × WidthsSized p.now.widths
    }
    ensures { Turns result }
{
    if !long && tests_bytes(f, t, p) {
        return if turn::is_short(t) { 8 } else { 8 * WORDS };
    }
    if order_of_words(p).is_some() {
        return known::within(8, most);
    }
    if p.roles.has_product() {
        return known::within(32, most);
    }
    let turns = known::within(BYTES / word::bytes(p.widths.working(f, t)), most);
    if seeks::fills_word(f, t, p, turns) {
        return turns;
    }
    let pairs = p.roles.nsums != 0 || p.ranges.any_third();
    let words = if pairs { WORDS } else { 1 };
    let least = 8 * words / word::bytes(p.widths.narrowest);
    if turns < least { least } else { turns }
}

/// Whether the turn only tests bytes, by sums of `And` or `Or` that are each 0 or 1. Such loops are
/// often short, so that one register is enough. In a short loop the tests may take wider lanes.
fn tests_bytes(f: &Func, t: &Turn, p: &Plan) -> bool
    requires {
        Found f.now t.now
        × Shapely p.now.bounds
        × Filled p.now.bounds f.now t.now
        × RolesSized p.now.roles
    }
    ensures { result ≡ true → NoStores f.now t.now × Idems p.now.roles }
{
    let bytes = if turn::is_short(t) {
        p.widths.narrowest
    } else {
        p.widths.widest
    };
    if bytes != Width::W8 || p.roles.nsums == 0 {
        return false;
    }
    for nth in 0..SUMS {
        if nth < p.roles.nsums {
            let sum = p.roles.sums[nth];
            match sum.fold {
                Fold::By { op: BinOp::And, .. } | Fold::By { op: BinOp::Or, .. } => {}
                _ => return false,
            }
            if p.bounds.of(f, t, reg(sum.tip)) > 1 {
                return false;
            }
        }
    }
    for row in 0..t.len() {
        if let Inst::Store { .. } = t.row(f, row) {
            return false;
        }
    }
    true
}

/// Names the wide loop, and starts its block.
fn open_loop(out: &mut Func, turns: u32, way: u64, laps: bool, long: bool, has_tail: bool) -> Wide
    requires { Sized out.old }
    ensures {
        Sized out.new
        × (result.top.id < BLOCKS)
        × (result.after.id < BLOCKS)
        × (result.trip.turns ≡ turns)
        × (result.trip.way ≡ way)
        × (result.laps ≡ laps)
        × OpenLoop out.old out.new result
        × Begun out.new result.top.id
        × (result.has_tail ≡ has_tail)
        × (result.tail.id < BLOCKS)
        × (result.join.id < BLOCKS)
    }
{
    let top = build::label(out);
    let after = build::label(out);
    let (tail, join) = tail::tail_labels(out, after, has_tail);
    let done = build::fresh(out, Class::Int);
    let limit = build::fresh(out, Class::Int);
    let all = build::fresh(out, Class::Int);
    build::start(out, top);
    Wide {
        top,
        after,
        done,
        limit,
        trip: Trip { all, turns, way },
        laps,
        long,
        has_tail,
        tail,
        join,
    }
}

fn body<'a>(
    f: &'a Func,
    t: &'a Turn,
    p: &'a Plan,
    out: &'a mut Func,
    set: &'a LaneSet,
    w: Wide,
) -> Body<'a>
    ensures {
        (scene_of result ≡ scene_for f.now t.now p.now w)
        × (result.e.out ≡ out)
        × (result.e.turns ≡ w.trip.turns)
        × (result.waiting ≡ Option.none)
        × (length result.groups ≡ 512)
        × ((row : ℕ) → get_or result.groups row Option.none ≡ Option.none)
        × Blank result
    }
{
    Body {
        f,
        t,
        p,
        e: Emitter {
            out,
            set,
            turns: w.trip.turns,
            ok: true,
            works: false,
        },
        trip: w.trip,
        done: w.done,
        groups: [None; ROWS],
        waiting: None,
        tips: [w.done; SUMS],
        sums: [sums::unset(w.done); SUMS],
    }
}

fn finish<'a>(b: Body<'a>, ok: bool) -> Emitter<'a>
    ensures { (result.out ≡ b.e.out) × (result.ok ≡ ok) }
{
    let mut e = b.e;
    e.ok = ok;
    e
}

/// Counts the turns, ends the loop's block and starts the one after it.
fn close_loop(e: &mut Emitter, w: Wide)
    requires {
        IsReady e.old
        × (w.top.id < BLOCKS)
        × (w.after.id < BLOCKS)
        × Begun (out_of e.old) w.top.id
        × (Whole (out_of e.old) → w.done.id < regs_of e.old)
    }
    ensures {
        Steady e.old e.new
        × CloseLoop (out_of e.old) (out_of e.new) w
        × Begun (out_of e.new) w.after.id
    }
{
    let next = laps::count_turn(e.out, w);
    let more = laps::goes_again(w, next);
    branch(e.out, w.top, more, w.top, w.after);
    build::start(e.out, w.after);
}

/// Goes back to the old loop, or past it if no turn is left.
fn leave(e: &mut Emitter, f: &Func, t: &Turn, tables: &Tables, s: &Final, w: Wide, y: Try)
    requires {
        IsReady e.old
        × (w.join.id < BLOCKS)
        × Begun (out_of e.old) w.join.id
        × Found f.now t.now
        × TablesSized tables.now
        × Noted f.now tables.now
        × SumsFew f.now t.now tables.now.plan.roles
        × (Whole (out_of e.old)
            → Restorable f.now t.now tables.now.plan.roles s.now (regs_of e.old))
    }
    ensures {
        Steady e.old e.new
        × Left f.now t.now tables.now.plan.roles s.now w y e.new.ok (out_of e.old) (out_of e.new)
    }
{
    e.ok &= restore(f, t, tables, e.out, s, w.trip.all);
    let more = test(Cond::Ne, w.trip.all, reg(y.all));
    branch(e.out, w.join, more, t.head, t.exit);
}

/// Writes the tests, and returns the open block in which they hold.
fn require_all(
    e: &mut Emitter,
    f: &Func,
    t: &Turn,
    tables: &Tables,
    held: &Held,
    w: Wide,
    y: Try,
) -> Label
    requires {
        IsReady e.old
        × Plain f.now t.now tables.now y
        × Turns w.trip.turns
        × (w.trip.way ≡ y.way)
        × Spares f.now t.now tables.now.plan.ranges w.trip.turns w.trip.way
        × (Whole (out_of e.old)
            → Under f.now t.now tables.now.plan.roles tables.now.plan.ranges y w.done.id
              × Three w w.done.id
              × (w.trip.all.id < regs_of e.old))
        × (w.has_tail ≡ true
            → TailOk f.now t.now tables.now.plan w.trip.turns w.trip.way × (w.laps ≡ false))
    }
    ensures {
        Steady e.old e.new
        × (result.id < BLOCKS)
        × Tested f.now t.now tables.now.plan held.now w y (out_of e.old) (out_of e.new) result.id
        × Begun (out_of e.new) result.id
    }
{
    let p = &tables.plan;
    let turns = w.trip.turns as u64;
    let order = order_of_words(p);
    let least = least_wide_turns(e.works, w.long, order, f, t, w.trip.way);
    build::start(e.out, y.tests);
    let enough = test(Cond::Uge, y.all, imm(turns * least));
    let mut here = require(e.out, y.tests, enough, t.head);
    here = require_count(t, &p.roles, e.out, here, y.count);
    here = require_picks(&p.roles, held, e.out, here, t.head);
    here = require_starts(f, t, &p.roles, e.out, here);
    here = require_small(&p.bounds, e.out, here, t.head);
    let kept = imm(laps::mask(w));
    bin_to(e.out, BinOp::And, Size::S64, w.trip.all, y.all, kept);
    let first = tail::rows_keep_order(f, t, w);
    here = require_apart(
        &p.ranges,
        e.out,
        here,
        w.reach(y),
        first,
        tables.most,
        t.head,
    );
    laps::set_limit(e.out, w);
    let zero = Inst::Move {
        dst: w.done,
        src: imm(0),
    };
    build::push(e.out, zero);
    here
}

/// Goes to the wide loop, if the lines before it had rules.
fn enter(e: &mut Emitter, block: Label, top: Label, head: Label)
    requires { IsReady e.old × (block.id < BLOCKS) × Begun (out_of e.old) block.id }
    ensures { Steady e.old e.new × Entering (out_of e.old) (out_of e.new) block top head e.old.ok }
{
    let to = if e.ok { top } else { head };
    build::end(e.out, block, Term::Jump { to });
}

/// Writes the rows and what follows the loop, and then `tests` if every row had a rule.
fn write(b: &mut Body, f: &Func, t: &Turn, tables: &Tables, w: Wide, y: Try) -> bool
    requires { Begins b.old f.now t.now tables.now w y }
    ensures {
        Sized (out_of b.new.e)
        × (fixed_of b.new.e ≡ fixed_of b.old.e)
        × Written f.now t.now tables.now.plan w y (out_of b.old.e) (out_of b.new.e) result
    }
{
    let held = sums::names(b);
    b.rows(&held);
    close_loop(&mut b.e, w);
    tail::write(b, &held, w, y);
    let last = Final {
        totals: totals(b, &held),
        tips: b.tips,
    };
    leave(&mut b.e, f, t, tables, &last, w, y);
    if !b.e.ok {
        return false;
    }
    let here = require_all(&mut b.e, f, t, tables, &held, w, y);
    sums::start(b, &held);
    enter(&mut b.e, here, w.top, t.head);
    true
}

/// Hands `out` back in the emitter, whose `ok` is what `write` returned.
fn run<'a>(
    f: &'a Func,
    out: &'a mut Func,
    set: &'a LaneSet,
    tables: &'a Tables,
    t: &'a Turn,
    w: Wide,
    y: Try,
) -> Emitter<'a>
    requires { Beginning f.now t.now tables.now w y out.old }
    ensures {
        (result.out.new ≡ out.new)
        × Sized (out_of result)
        × Written f.now t.now tables.now.plan w y out.old (out_of result) result.ok
    }
{
    let mut b = body(f, t, &tables.plan, out, set, w);
    let ok = write(&mut b, f, t, tables, w, y);
    finish(b, ok)
}

/// Writes the wide loop, if the rows may run side by side.
fn attempt<'a>(
    f: &'a Func,
    out: &'a mut Func,
    set: &'a LaneSet,
    tables: &'a Tables,
    t: &'a Turn,
    y: Try,
) -> bool
    requires {
        Sized out.old
        × Plain f.now t.now tables.now y
        × Filled tables.now.plan.bounds f.now t.now
        × (Whole out.old
            → Under f.now t.now tables.now.plan.roles tables.now.plan.ranges y out.old.nregs
              × (y.tests.id < out.old.nblocks))
    }
    ensures {
        Sized out.new
        × Tried f.now t.now tables.now.plan.roles tables.now.plan.ranges y out.old out.new result
    }
{
    let p = &tables.plan;
    let way = y.way;
    let is_open = laps::is_open(f, t, tables, way);
    let long = is_open & !tables.laps;
    let turns = turns_at_once(f, t, p, tables.most, long);
    let fits = p.ranges.fit_lanes(gain::pays_gathers(f, t, p)) & (is_open | !tables.laps);
    if !fits || !p.ranges.are_orderly(f, t, turns, way) {
        return false;
    }
    let laps = laps::may_lap(f, t, p, way, long);
    let suits = tail::suits(f, t, p, turns, way);
    let has_tail = suits & !laps;
    let w = open_loop(out, turns, way, laps, long, has_tail);
    let e = run(f, out, set, tables, t, w, y);
    e.ok
}

/// How many turns the loop takes.
fn turns_left(out: &mut Func, c: Count) -> Reg
    requires { Sized out.old }
    ensures {
        Sized out.new
        × (Whole out.new → (out.old.nregs ≤ result.id) × (result.id < out.new.nregs))
        × Gives out.old out.new
            (λ area ρ ρ'. ρ' result.id ≡ left_of (ρ c.first.id) (ρ c.end.id) c.way)
    }
{
    let gap = bin(out, BinOp::Sub, Size::S64, c.end, reg(c.first));
    let left = bin(out, BinOp::Mul, Size::S64, gap, imm(c.way));
    bin(out, BinOp::Add, Size::S64, left, imm(1))
}

/// Finds the ranges, and lists the registers that a guess may take to be small.
fn find_ranges(p: &mut Plan, f: &Func, t: &Turn, out: &mut Func, way: u64, lax: bool) -> bool
    requires { Found f.now t.now × Sized out.old × PlanSized p.old }
    ensures {
        Sized out.new
        × PlanSized p.new
        × (p.new.roles ≡ p.old.roles)
        × Listed p.new.bounds f.now t.now
        × Hands p.new.bounds f.now t.now
        × (result ≡ true → Whole out.new → RangesOk f.now t.now p.new.ranges out.new.nregs)
        × Gives out.old out.new (λ area ρ ρ'.
          result ≡ true → Starting f.now t.now p.old.roles out.old.nregs p.new.ranges way area ρ ρ')
    }
{
    p.bounds.list_kept(f, t, &p.roles);
    p.bounds.list_handed(f, t, &p.roles);
    p.ranges.fill(f, t, &p.roles, out, way, lax)
}

/// Finds the ranges going the way of the counter, or else the other way, and returns the way.
/// Only where neither way fits all of them may some run against the other.
fn find_way(p: &mut Plan, f: &Func, t: &Turn, out: &mut Func, first: u64) -> Option<u64>
    requires { Found f.now t.now × Sized out.old × PlanSized p.old × Ways first }
    ensures {
        Sized out.new
        × PlanSized p.new
        × (p.new.roles ≡ p.old.roles)
        × Listed p.new.bounds f.now t.now
        × Hands p.new.bounds f.now t.now
        × FoundWay f.now t.now p.old.roles p.new.ranges out.old out.new result
    }
{
    let other = word::neg(first);
    if find_ranges(p, f, t, out, first, false) {
        return Some(first);
    }
    if find_ranges(p, f, t, out, other, false) {
        return Some(other);
    }
    if find_ranges(p, f, t, out, first, true) {
        return Some(first);
    }
    if find_ranges(p, f, t, out, other, true) {
        return Some(other);
    }
    None
}

fn guess(p: &mut Plan, f: &Func, t: &Turn, set: &LaneSet, kept: u64)
    requires {
        Found f.now t.now
        × PlanSized p.old
        × Listed p.old.bounds f.now t.now
        × Hands p.old.bounds f.now t.now
    }
    ensures {
        PlanSized p.new
        × (p.new.roles ≡ p.old.roles)
        × (p.new.ranges ≡ p.old.ranges)
        × Listed p.new.bounds f.now t.now
        × Hands p.new.bounds f.now t.now
        × Filled p.new.bounds f.now t.now
    }
{
    p.bounds.fill(f, t, kept);
    p.widths.fill(f, t, &p.roles, &p.bounds, set);
}

/// Fills the block of tests, and returns whether it leads to a wide loop.
fn try_lanes<'a>(
    f: &'a Func,
    out: &'a mut Func,
    set: &'a LaneSet,
    tables: &mut Tables,
    t: &'a Turn,
    y: Try,
) -> bool
    requires {
        Sized out.old
        × Plain f.now t.now tables.old y
        × (Whole out.old
            → Under f.now t.now tables.old.plan.roles tables.old.plan.ranges y out.old.nregs
              × (y.tests.id < out.old.nblocks))
    }
    ensures {
        Sized out.new
        × Tried f.now t.now tables.old.plan.roles tables.old.plan.ranges y out.old out.new true
        × TablesSized tables.new
        × Noted f.now tables.new
    }
{
    let mut guesses = GUESSES;
    if tables.plan.bounds.seem_halves(f, &tables.lines, t) {
        guesses[0] = 0xffff;
        guesses[3] = u64::MAX;
    }
    for k in 0..guesses.len() {
        guess(&mut tables.plan, f, t, set, guesses[k]);
        if attempt(f, out, set, tables, t, y) {
            return true;
        }
    }
    build::start(out, y.tests);
    build::end(out, y.tests, Term::Jump { to: t.head });
    false
}

/// Fills the block of tests, and writes the wide loop or the lines that stand for it.
fn widen<'a>(
    f: &'a Func,
    out: &'a mut Func,
    set: &'a LaneSet,
    tables: &mut Tables,
    t: &'a Turn,
    y: Try,
) -> bool
    requires {
        Sized out.old
        × Plain f.now t.now tables.old y
        × (Whole out.old
            → Under f.now t.now tables.old.plan.roles tables.old.plan.ranges y out.old.nregs
              × (y.tests.id < out.old.nblocks))
    }
    ensures {
        Sized out.new
        × Tried f.now t.now tables.old.plan.roles tables.old.plan.ranges y out.old out.new true
        × TablesSized tables.new
        × Noted f.now tables.new
    }
{
    if tables.plan.ranges.len == 0 && tables.plan.roles.nsums == 0 {
        return skip::write(f, out, tables, t, y);
    }
    let Some(item) = moves::find(f, t, &tables.plan) else {
        return try_lanes(f, out, set, tables, t, y);
    };
    if !moves::may_repeat(f, &tables.lines, item, y.way) {
        return moves::write(f, out, tables, t, y, item);
    }
    let rest = moves::write_beside(f, out, tables, t, y, item);
    try_lanes(f, out, set, tables, t, y.at(rest));
    true
}

/// Ends `block` with a jump to the turn's loop, by way of a wide loop or, with `holds`, of a copy
/// that holds cells.
fn precede<'a>(
    f: &'a Func,
    out: &'a mut Func,
    set: &'a LaneSet,
    tables: &mut Tables,
    block: Label,
    t: &'a Turn,
    holds: bool,
) -> bool
    requires {
        Found f.now t.now
        × Sized out.old
        × (block.id < BLOCKS)
        × Begun out.old block.id
        × (Whole out.old → Tabled f.now out.old)
        × TablesSized tables.old
        × Noted f.now tables.old
    }
    ensures {
        Sized out.new
        × LeavesBy f.now (old_of f.now) out.old out.new block.id (jump t.now.head.id)
        × TablesSized tables.new
        × Noted f.now tables.new
    }
{
    let Some(y) = prepare(f, out, tables, block, t, holds) else {
        return false;
    };
    if holds {
        return hold::copy_loop(f, out, tables, t, y);
    }
    widen(f, out, set, tables, t, y)
}

/// More lines and registers than the tries for a usual loop write. The largest turn may write more
/// in its four tries, and then the tables fill and the function stays as it was.
const ROOM: usize = 8192;

/// And more blocks.
const BLOCK_ROOM: usize = 256;

/// Whether the tables take the rest of `f` and the tries for one more loop. Where they fill up,
/// every loop of the function stays as it was.
pub fn has_room(f: &Func, out: &Func) -> bool
    requires { Sized f.now × Sized out.now }
{
    out.nblocks + BLOCK_ROOM <= mid::BLOCKS
        && out.nregs + ROOM <= mid::MAX_GROWN_REGS
        && out.ninsts + f.ninsts + ROOM <= mid::MAX_GROWN_INSTS
}

/// Ends `block` with a jump to `to`, by way of what `precede` writes if `to` is a loop that gains.
pub fn jump<'a>(
    f: &'a Func,
    out: &'a mut Func,
    set: &'a LaneSet,
    t: &mut Tables,
    block: Label,
    to: Label,
    holds: bool,
) -> bool
    requires {
        Sized f.now
        × Shaped f.now
        × (to.id < f.now.nblocks)
        × Sized out.old
        × (block.id < BLOCKS)
        × Begun out.old block.id
        × (Whole out.old → Tabled f.now out.old)
        × TablesSized t.old
        × Noted f.now t.old
    }
    ensures {
        Sized out.new
        × LeavesBy f.now (old_of f.now) out.old out.new block.id (jump to.id)
        × TablesSized t.new
        × Noted f.now t.new
    }
{
    if has_room(f, out) && to.id != block.id {
        if let Some(found) = turn::find(f, to, &mut t.list, turn::most_rows(holds)) {
            if may_gain(f, &found, holds) && (holds || !is_left(f, to, t.laps)) {
                return precede(f, out, set, t, block, &found, holds);
            }
        }
    }
    build::end(out, block, Term::Jump { to });
    false
}
