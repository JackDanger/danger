// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Facts between two registers: a recorded `x + a < y + b` decides tests of `x + c` against `y +
//! d`.

pub mod extremes;
mod limits;

ghost { from Rattle.mid.specs.TheConstants use REGS };
ghost { from Rattle.mid.types use Cond, Operand, Test-Type as Test };
ghost { from Rattle.shallow.specs.Levels use Descends };
ghost {
  from Rattle.simplify.specs.Rules.Gaps use
    Above as Above_, Asked, AskedIn, BelowAt, BelowBy, BelowIn, Big, Exact, GapFrom, HintGap,
    Hinted, NeitherWraps, Ordered, PartOf, Reaches, Ready as Ready_, Room as Room_, SaysOf, Small,
    StaysExact, Strict, SumOf, UpperOf, Wanted, Wants, level, nregs_in, order_levels, ordering
};
ghost { from Rattle.simplify.specs.Walk.Conditions use LiveTest };
ghost { from Rattle.simplify.specs.Walk.Told use Readable as Readable_ };
ghost { from Rattle.simplify.specs.Walk.Values use known_at };
ghost { from Rattle.stack.specs.Machine use Goes, lifted };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use Passes as T };

mod rests;

use crate::values::known::Truth;
use crate::walk::deciding::{conditions, reach, steps, sums};
use crate::walk::state::Tables;
use crate::walk::tables::value_table::{Expr, Key};
use crate::walk::tables::values::{Values, def};
use crate::walk::words::pairs;
use ids::Label;
use machine::{Size, Width};
use mid::{BinOp, Cond, Func, Inst, Operand, Reg, Test};
use mid_flow::dom::Dom;
use mid_func::operand::reg;
use shallow::{FixedStack, Nested, run};
use stack::Step;
use support::word;

/// A test `lhs < rhs` whose outcome may be recorded. It is a hint: the value table decides.
#[derive(Clone, Copy)]
pub struct Hint {
    pub w: Width,
    pub lhs: Reg,
    pub rhs: Reg,
}

pub const SLOTS: usize = 2048;

/// The last two tests noted in each slot. A hint of an earlier walk fails at the table, or holds.
#[derive(Drop)]
pub struct Hints {
    pub newest: [Hint; SLOTS],
    pub older: [Hint; SLOTS],
    pub limits: [Limit; SLOTS],
    /// The number of this walk.
    pub walk: u64,
}

/// The register with which another was first compared in a walk, as a counter is with its limit.
#[derive(Clone, Copy)]
pub struct Limit {
    pub of: Reg,
    pub by: Reg,
    pub walk: u64,
}

impl Hints {
    fn put(&mut self, at: usize, hint: Hint)
        requires { at < 2048 }
    {
        self.older[at] = self.newest[at];
        self.newest[at] = hint;
    }

    /// Forgets the limits that earlier walks noted.
    pub fn forget_limits(&mut self) {
        self.walk = self.walk.wrapping_add(1);
    }

    fn note_limit(&mut self, of: Reg, by: Reg) {
        let (at, walk) = (of.id as usize % SLOTS, self.walk);
        if self.limits[at].walk != walk {
            self.limits[at] = Limit { of, by, walk };
        }
    }
}

/// `base + by`, modulo 2^64.
#[derive(Clone, Copy)]
struct Sum {
    base: Reg,
    by: i64,
}

fn sum_of(out: &Func, v: &Values, r: Reg) -> Sum
    requires { Readable_ out.now v.now × (r.id < out.now.nregs) }
    ensures { SumOf out.now v.now r result }
{
    match def(out, v, reg(r)) {
        Inst::Bin {
            op: BinOp::Add,
            s: Size::S64,
            lhs: Operand::Reg { reg: base },
            rhs: Operand::Imm { bits },
            ..
        } if word::fits_i32(bits) => Sum {
            base,
            by: word::signed(bits),
        },
        _ => Sum { base: r, by: 0 },
    }
}

/// Whether the sum is known not to wrap.
fn is_exact(v: &Values, sum: Sum) -> bool
    requires { (sum.base.id < REGS) × Big sum.by }
    ensures { T result → Exact (known_at v.now sum.base.id) sum.by }
{
    let k = v.known_of(reg(sum.base));
    if sum.by >= 0 {
        k.hi <= u64::MAX - sum.by as u64
    } else {
        k.lo >= (0 - sum.by) as u64
    }
}

/// Whether the sum does not wrap, for a caller who knows that it ends at or below a word.
fn stays_exact(v: &Values, sum: Sum) -> bool
    requires { (sum.base.id < REGS) × Big sum.by }
    ensures { T result → StaysExact (known_at v.now sum.base.id) sum.by }
{
    sum.by >= 0 || is_exact(v, sum)
}

/// The slot does not depend on which of the two is the lower.
fn slot(a: Reg, b: Reg) -> usize
    ensures { result < 2048 }
{
    ((a.id as u64 + b.id as u64) * 30 + (a.id ^ b.id) as u64) as usize % SLOTS
}

/// Notes a canonical test whose outcome has been recorded.
pub fn note(out: &Func, t: &mut Tables, test: Test)
    requires { Readable_ out.now t.old.values × LiveTest out.now test }
    ensures { Hinted t.old t.new }
{
    reach::note(&mut t.signed, test);
    if let Test::Int {
        cond: Cond::Ult,
        w,
        lhs: Operand::Reg { reg: lhs },
        rhs: Operand::Reg { reg: rhs },
    } = test
    {
        let low = sum_of(out, &t.values, lhs).base;
        let high = sum_of(out, &t.values, rhs).base;
        t.hints.note_limit(low, high);
        t.hints.note_limit(high, low);
        let hint = Hint { w, lhs, rhs };
        t.hints.put(slot(low, high), hint);
        let (first, second) = (
            extremes::uncapped(out, &t.values, low),
            extremes::uncapped(out, &t.values, high),
        );
        if first.id != low.id || second.id != high.id {
            t.hints.put(slot(first, second), hint);
        }
        extremes::note_parts(out, t, low, high, hint);
        extremes::note_parts(out, t, high, low, hint);
    }
}

/// How far `low` lies below `high` at least, given that `p + strict <= q`.
fn between(out: &Func, v: &Values, p: Reg, q: Reg, strict: i64, low: Reg, high: Reg) -> Option<i64>
    requires {
        Readable_ out.now v.now × (p.id < out.now.nregs) × (q.id < out.now.nregs) × Strict strict
    }
    ensures { GapFrom out.now v.now p q strict low high result }
{
    let under = sum_of(out, v, p);
    let over = sum_of(out, v, q);
    if under.base.id == low.id
        && over.base.id == high.id
        && is_exact(v, under)
        && is_exact(v, over)
    {
        Some(under.by + strict - over.by)
    } else {
        past_cap(out, v, p, q, strict, low, high)
    }
}

/// `extremes::under_cap`, where `note` wrote the slot of the two in this walk.
fn past_cap(out: &Func, v: &Values, p: Reg, q: Reg, strict: i64, low: Reg, high: Reg) -> Option<i64>
    requires {
        Readable_ out.now v.now × (p.id < out.now.nregs) × (q.id < out.now.nregs) × Strict strict
    }
    ensures { GapFrom out.now v.now p q strict low high result }
{
    if sum_of(out, v, p).base.id != p.id || extremes::uncapped(out, v, p).id != p.id {
        return None;
    }
    extremes::under_cap(out, v, p, q, strict, low, high)
}

fn by_hint(
    out: &Func,
    t: &Tables,
    dom: &Dom,
    at: Label,
    hint: Hint,
    low: Reg,
    high: Reg,
) -> Option<i64>
    requires { Asked out.now t.now dom.now at }
    ensures { HintGap out.now t.now dom.now at low high result }
{
    let v = &t.values;
    if hint.lhs.id as usize >= out.nregs || hint.rhs.id as usize >= out.nregs {
        return None;
    }
    if !v.known_of(reg(hint.lhs)).fits(hint.w) || !v.known_of(reg(hint.rhs)).fits(hint.w) {
        return None;
    }
    match conditions::recorded_int(
        &t.table,
        dom,
        at,
        Cond::Ult,
        hint.w,
        reg(hint.lhs),
        reg(hint.rhs),
    ) {
        Truth::Holds => between(out, v, hint.lhs, hint.rhs, 1, low, high),
        Truth::Fails => between(out, v, hint.rhs, hint.lhs, 0, low, high),
        Truth::Unknown => None,
    }
}

fn reaches(gap: Option<i64>, wanted: i64) -> bool
    ensures { T result → Reaches gap wanted }
{
    match gap {
        Some(by) => by >= wanted,
        None => false,
    }
}

/// Where a question is asked.
#[derive(Drop)]
pub struct Question<'a, 'b, 'c> {
    pub out: &'a Func,
    pub t: &'b Tables,
    pub dom: &'c Dom,
    pub at: Label,
}

/// A sum that `r` is at or below, if that sum does not wrap. Where `r` adds a register of small
/// range, that register counts as its largest value.
fn upper_sum(out: &Func, v: &Values, r: Reg) -> Sum
    requires { Readable_ out.now v.now × (r.id < out.now.nregs) }
    ensures { UpperOf out.now v.now r result }
{
    if let Inst::Bin {
        op: BinOp::Add,
        s: Size::S64,
        lhs: Operand::Reg { reg: x },
        rhs: Operand::Reg { reg: y },
        ..
    } = def(out, v, reg(r))
    {
        let kx = v.known_of(reg(x)).hi;
        let ky = v.known_of(reg(y)).hi;
        if ky <= MAX_ADDED && ky <= kx {
            return Sum {
                base: x,
                by: ky as i64,
            };
        }
        if kx <= MAX_ADDED {
            return Sum {
                base: y,
                by: kx as i64,
            };
        }
    }
    sum_of(out, v, r)
}

/// `upper_sum` counts a register as its largest value only where that is at most this.
const MAX_ADDED: u64 = 0xffff;

/// How many levels of further questions `is_below` may ask. Each level multiplies the work.
const MAX_DEPTH: u32 = 3;

/// Room for two levels at each depth, since an order is retried with `low` at its largest.
const LEVELS: usize = 2 * MAX_DEPTH as usize + 1;

/// Whether `low + strict <= high` as integers, where neither sum wraps, with at most `depth`
/// levels of further questions.
#[derive(Clone, Copy)]
struct Order {
    low: Sum,
    high: Sum,
    strict: i64,
    depth: u32,
    /// Whether `low` is taken at its largest already.
    is_raised: bool,
}

/// An order that holds if its bases are `wanted` apart, and what it has asked to learn that.
#[derive(Clone, Copy)]
struct Waiting {
    order: Order,
    wanted: i64,
    on: Awaited,
}

#[derive(Clone, Copy)]
enum Awaited {
    /// That the difference of the bases does not wrap.
    Difference,
    /// That the lower base, a difference, does not wrap.
    Rest { from: Reg },
    /// That what the lower base is taken from lies low enough.
    Minuend,
}

type Next = Step<Order, Waiting, bool>;

/// Asks whether `a + strict <= b`. A sum that adds cannot wrap where it stays at or below `b`.
fn below(q: &Question, a: Reg, b: Reg, strict: i64, depth: u32) -> Order
    requires {
        AskedIn q.now × (a.id < nregs_in q.now) × (b.id < nregs_in q.now) × Room_ strict depth
    }
    ensures {
        Ready_ q.now result
        × (result.depth ≡ depth)
        × (Ordered q.now result → BelowIn q.now a b strict)
    }
{
    Order {
        low: sum_of(q.out, &q.t.values, a),
        high: sum_of(q.out, &q.t.values, b),
        strict,
        depth,
        is_raised: false,
    }
}

impl<'a, 'b, 'c> Nested<Order> for Question<'a, 'b, 'c> {
    type Frame = Waiting;

    type Value = bool;

    ghost contract = { lifted ordering };

    ghost levels = { order_levels };

    #[inline(always)]
    fn start(&mut self, order: Order) -> Next {
        let Order { low, high, .. } = order;
        if !neither_wraps(&self.t.values, low, high) {
            return raised(self, order);
        }
        let wanted = low.by + order.strict - high.by;
        if low.base.id == high.base.id {
            return if wanted <= 0 {
                Step::Done(true)
            } else {
                raised(self, order)
            };
        }
        if is_hinted(self, low.base, high.base, wanted) {
            return Step::Done(true);
        }
        if is_past_limit(self, low.base, high.base, wanted) {
            return Step::Done(true);
        }
        if is_near(self, low.base, high.base, wanted) {
            return Step::Done(true);
        }
        if order.depth == 0 {
            return raised(self, order);
        }
        by_difference(self, order, wanted)
    }

    #[inline(always)]
    fn resume(&mut self, waiting: Waiting, holds: bool) -> Next {
        let Waiting { order, wanted, on } = waiting;
        match on {
            Awaited::Rest { from } if holds => Step::Call(
                below(self, from, order.high.base, wanted, order.depth - 1),
                Waiting {
                    on: Awaited::Minuend,
                    ..waiting
                },
            ),
            _ if holds => Step::Done(true),
            Awaited::Difference => by_minuend(self, order, wanted),
            Awaited::Rest { .. } | Awaited::Minuend => raised(self, order),
        }
    }
}

/// Whether neither sum wraps, if the two are in order.
fn neither_wraps(v: &Values, low: Sum, high: Sum) -> bool
    requires { (low.base.id < REGS) × (high.base.id < REGS) × Big low.by × Big high.by }
    ensures { T result → NeitherWraps v.now low high }
{
    // Where `low` adds and `high` takes away, the order itself keeps `high` from wrapping.
    let is_reached = high.by < 0 && low.by >= 0;
    (is_reached || is_exact(v, high)) && stays_exact(v, low)
}

/// Whether `low + wanted <= high`, by the tests noted for the two.
fn is_hinted(q: &Question, low: Reg, high: Reg, wanted: i64) -> bool
    requires { AskedIn q.now }
    ensures {
        T result → HintGap q.now.out.now q.now.t.now q.now.dom.now q.now.at low high (Some wanted)
    }
{
    let place = slot(low, high);
    let newest = q.t.hints.newest[place];
    if reaches(by_hint(q.out, q.t, q.dom, q.at, newest, low, high), wanted) {
        return true;
    }
    let older = q.t.hints.older[place];
    reaches(by_hint(q.out, q.t, q.dom, q.at, older, low, high), wanted)
}

/// The gap that the newer of the tests noted for the two gives.
fn hinted(q: &Question, low: Reg, high: Reg) -> Option<i64>
    requires { AskedIn q.now }
    ensures { HintGap q.now.out.now q.now.t.now q.now.dom.now q.now.at low high result }
{
    let place = slot(low, high);
    match by_hint(q.out, q.t, q.dom, q.at, q.t.hints.newest[place], low, high) {
        None => by_hint(q.out, q.t, q.dom, q.at, q.t.hints.older[place], low, high),
        found => found,
    }
}

/// The largest gap to a limit that is added to another.
const MAX_TO_LIMIT: i64 = 0x1000_0000;

/// The same as `is_hinted`, by way of the limit of `low`, if that reads a phi.
fn is_past_limit(q: &Question, low: Reg, high: Reg, wanted: i64) -> bool
    requires { AskedIn q.now × (low.id < nregs_in q.now) × Wanted wanted 0 }
    ensures {
        T result → HintGap q.now.out.now q.now.t.now q.now.dom.now q.now.at low high (Some wanted)
    }
{
    let Limit { of, by, walk } = q.t.hints.limits[low.id as usize % SLOTS];
    if walk != q.t.hints.walk || of.id != low.id || by.id == high.id {
        return false;
    }
    let Inst::Move { .. } = def(q.out, &q.t.values, reg(low)) else {
        return false;
    };
    let Some(first) = hinted(q, low, by) else {
        return false;
    };
    if first > MAX_TO_LIMIT || first < 0 - MAX_TO_LIMIT {
        return false;
    }
    is_hinted(q, by, high, wanted - first)
}

/// Whether `low` passes `high` by no more than `0 - wanted`, by the largest value of their
/// difference. Where that wraps, `low` is the lower.
fn is_near(q: &Question, low: Reg, high: Reg, wanted: i64) -> bool
    requires { AskedIn q.now × Wanted wanted 0 }
    ensures {
        T result → HintGap q.now.out.now q.now.t.now q.now.dom.now q.now.at low high (Some wanted)
    }
{
    if wanted >= 0 {
        return false;
    }
    let expr = Expr::Bin {
        op: BinOp::Sub,
        s: Size::S64,
        lhs: reg(low),
        rhs: reg(high),
    };
    let Some(value) = q.t.table.find(q.dom, &Key::Pure { expr }, q.at) else {
        return false;
    };
    q.t.values.known_of(value).hi <= (0 - wanted) as u64
}

/// Goes by what is known of the difference of the bases.
#[inline(always)]
fn by_difference(q: &Question, order: Order, wanted: i64) -> Next
    requires { Wants q.now order wanted }
    ensures goes { Goes ordering q.now order q.now result }
    ensures descends { Descends order_levels (level order) 3 result }
{
    let (low, high) = (order.low.base, order.high.base);
    let expr = Expr::Bin {
        op: BinOp::Sub,
        s: Size::S64,
        lhs: reg(high),
        rhs: reg(low),
    };
    let Some(value) = q.t.table.find(q.dom, &Key::Pure { expr }, q.at) else {
        return by_minuend(q, order, wanted);
    };
    let least = q.t.values.known_of(value).lo;
    if wanted <= 0 || least < wanted as u64 {
        return by_minuend(q, order, wanted);
    }
    if were_ordered(q, low, high) {
        return Step::Done(true);
    }
    let on = Awaited::Difference;
    Step::Call(
        below(q, low, high, 0, order.depth - 1),
        Waiting { order, wanted, on },
    )
}

/// Whether a test of the two themselves found `low` at most `high`.
fn were_ordered(q: &Question, low: Reg, high: Reg) -> bool
    requires { AskedIn q.now }
    ensures { T result → BelowIn q.now low high (pos 0) }
{
    let w = Width::W64;
    let above = Hint {
        w,
        lhs: high,
        rhs: low,
    };
    if reaches(by_hint(q.out, q.t, q.dom, q.at, above, low, high), 0) {
        return true;
    }
    let under = Hint {
        w,
        lhs: low,
        rhs: high,
    };
    reaches(by_hint(q.out, q.t, q.dom, q.at, under, low, high), 0)
}

/// A difference that does not wrap is at most what it is taken from.
fn by_minuend(q: &Question, order: Order, wanted: i64) -> Next
    requires { Wants q.now order wanted }
    ensures goes { Goes ordering q.now order q.now result }
    ensures descends { Descends order_levels (level order) 2 result }
{
    match def(q.out, &q.t.values, reg(order.low.base)) {
        Inst::Bin {
            op: BinOp::Sub,
            s: Size::S64,
            lhs: Operand::Reg { reg: from },
            rhs: Operand::Reg { reg: taken },
            ..
        } if wanted >= 0 => {
            let on = Awaited::Rest { from };
            Step::Call(
                below(q, taken, from, 0, order.depth - 1),
                Waiting { order, wanted, on },
            )
        }
        _ => raised(q, order),
    }
}

/// The last try: `low` is taken at its largest.
fn raised(q: &Question, order: Order) -> Next
    requires { Ready_ q.now order }
    ensures goes { Goes ordering q.now order q.now result }
    ensures descends { Descends order_levels (level order) 0 result }
{
    if order.is_raised {
        return Step::Done(false);
    }
    match largest(q.out, &q.t.values, order.low) {
        Some(low) => Step::Tail(Order {
            low,
            is_raised: true,
            ..order
        }),
        None => Step::Done(false),
    }
}

/// A sum of another register that `low` is at or below, if that sum does not wrap.
#[inline(always)]
fn largest(out: &Func, v: &Values, low: Sum) -> Option<Sum>
    requires { Readable_ out.now v.now × (low.base.id < out.now.nregs) × Small low.by }
    ensures { IfSome result (Above_ out.now v.now low) }
{
    let most = upper_sum(out, v, low.base);
    if most.base.id == low.base.id || low.by < 0 || most.by < 0 {
        return None;
    }
    let under = sum_of(out, v, most.base);
    let both = Sum {
        base: most.base,
        by: most.by + low.by,
    };
    if under.by > 0 {
        return Some(Sum {
            base: under.base,
            by: both.by + under.by,
        });
    }
    Some(both)
}

/// Whether `a + strict <= b`.
pub fn is_below(out: &Func, t: &Tables, dom: &Dom, at: Label, a: Reg, b: Reg, strict: i64) -> bool
    requires {
        Asked out.now t.now dom.now at
        × (a.id < out.now.nregs)
        × (b.id < out.now.nregs)
        × Strict strict
    }
    ensures { T result → BelowBy out.now t.now dom.now at a b strict }
{
    let mut q = Question { out, t, dom, at };
    let order = below(&q, a, b, strict, MAX_DEPTH);
    run(&mut q, order, FixedStack::<_, LEVELS>::new())
}

/// Whether `a + strict <= b` at this width.
fn is_below_at(
    out: &Func,
    t: &Tables,
    dom: &Dom,
    at: Label,
    w: Width,
    a: Reg,
    b: Reg,
    strict: i64,
) -> bool
    requires {
        Asked out.now t.now dom.now at
        × (a.id < out.now.nregs)
        × (b.id < out.now.nregs)
        × Strict strict
    }
    ensures { T result → BelowAt out.now t.now dom.now at w a b strict }
{
    if !t.values.known_of(reg(b)).fits(w) {
        return false;
    }
    if is_within(out, t, dom, at, a, b, strict) {
        return true;
    }
    if is_part_below(out, t, dom, at, a, b, strict) {
        return true;
    }
    limits::is_below(out, t, dom, at, a, b, strict)
}

/// Two registers that a third is at or below, or at or above.
#[derive(Clone, Copy)]
pub struct Wholes {
    one: Reg,
    other: Reg,
}

/// What the register has some of the bits of, or is the lower of.
fn wholes_of(out: &Func, v: &Values, part: Reg) -> Option<Wholes>
    requires { Readable_ out.now v.now × (part.id < out.now.nregs) }
    ensures { IfSome result (PartOf out.now v.now part) }
{
    match def(out, v, reg(part)) {
        Inst::Bin {
            op: BinOp::And,
            lhs: Operand::Reg { reg: one },
            rhs: Operand::Reg { reg: other },
            ..
        } => Some(Wholes { one, other }),
        Inst::Zext { src, .. } => Some(Wholes {
            one: src,
            other: src,
        }),
        _ => extremes::least_of(out, v, part),
    }
}

/// Whether `a + strict <= b`, also by the two of which `b` is the higher.
fn is_within(out: &Func, t: &Tables, dom: &Dom, at: Label, a: Reg, b: Reg, strict: i64) -> bool
    requires {
        Asked out.now t.now dom.now at
        × (a.id < out.now.nregs)
        × (b.id < out.now.nregs)
        × Strict strict
    }
    ensures { T result → BelowBy out.now t.now dom.now at a b strict }
{
    if is_below(out, t, dom, at, a, b, strict) {
        return true;
    }
    let Some(Wholes { one, other }) = extremes::greatest_of(out, &t.values, b) else {
        return false;
    };
    if is_below(out, t, dom, at, a, one, strict) {
        return true;
    }
    is_below(out, t, dom, at, a, other, strict)
}

/// Whether `a + strict <= b`, by a register of which `a` is a part.
fn is_part_below(out: &Func, t: &Tables, dom: &Dom, at: Label, a: Reg, b: Reg, strict: i64) -> bool
    requires {
        Asked out.now t.now dom.now at
        × (a.id < out.now.nregs)
        × (b.id < out.now.nregs)
        × Strict strict
    }
    ensures { T result → BelowBy out.now t.now dom.now at a b strict }
{
    let Some(Wholes { one, other }) = wholes_of(out, &t.values, a) else {
        return false;
    };
    if is_within(out, t, dom, at, other, b, strict) {
        return true;
    }
    one.id != other.id && is_within(out, t, dom, at, one, b, strict)
}

/// Decides `a < b`.
fn less(out: &Func, t: &Tables, dom: &Dom, at: Label, w: Width, a: Reg, b: Reg) -> Truth
    requires { Asked out.now t.now dom.now at × (a.id < out.now.nregs) × (b.id < out.now.nregs) }
    ensures {
        SaysOf out.now t.now dom.now at (Test.Int Cond.Ult w (Operand.Reg a) (Operand.Reg b)) result
    }
{
    if is_below_at(out, t, dom, at, w, a, b, 1) {
        Truth::Holds
    } else if is_below_at(out, t, dom, at, w, b, a, 0) {
        Truth::Fails
    } else {
        Truth::Unknown
    }
}

fn equal(out: &Func, t: &Tables, dom: &Dom, at: Label, w: Width, a: Reg, b: Reg) -> Truth
    requires { Asked out.now t.now dom.now at × (a.id < out.now.nregs) × (b.id < out.now.nregs) }
    ensures {
        SaysOf out.now t.now dom.now at (Test.Int Cond.Eq w (Operand.Reg a) (Operand.Reg b)) result
    }
{
    if is_below_at(out, t, dom, at, w, a, b, 1) || is_below_at(out, t, dom, at, w, b, a, 1) {
        Truth::Fails
    } else {
        Truth::Unknown
    }
}

/// `conditions::decide`, and where that does not know, the gap between the operands.
pub fn decide(out: &Func, t: &Tables, dom: &Dom, at: Label, test: Test) -> Truth
    requires { Asked out.now t.now dom.now at × LiveTest out.now test }
    ensures { SaysOf out.now t.now dom.now at test result }
{
    let direct = conditions::decide(t, dom, at, test);
    if direct != Truth::Unknown {
        return direct;
    }
    let long = pairs::decide(out, &t.values, test);
    if long != Truth::Unknown {
        return long;
    }
    let signed = reach::tests::decide(out, t, dom, at, test);
    if signed != Truth::Unknown {
        return signed;
    }
    let stepped = steps::decide(out, t, dom, at, test);
    if stepped != Truth::Unknown {
        return stepped;
    }
    let Test::Int {
        cond,
        w,
        lhs: Operand::Reg { reg: a },
        rhs: Operand::Reg { reg: b },
    } = test
    else {
        return rests::decide(out, t, dom, at, test);
    };
    let summed = sums::decide(out, t, dom, at, test);
    if summed != Truth::Unknown {
        return summed;
    }
    match cond {
        Cond::Ult => less(out, t, dom, at, w, a, b),
        Cond::Ugt => less(out, t, dom, at, w, b, a),
        Cond::Uge => less(out, t, dom, at, w, a, b).opposite(),
        Cond::Ule => less(out, t, dom, at, w, b, a).opposite(),
        Cond::Eq => equal(out, t, dom, at, w, a, b),
        Cond::Ne => equal(out, t, dom, at, w, a, b).opposite(),
        Cond::Slt | Cond::Sle | Cond::Sgt | Cond::Sge => Truth::Unknown,
    }
}
