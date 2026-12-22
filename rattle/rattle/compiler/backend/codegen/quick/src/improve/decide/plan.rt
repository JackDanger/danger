// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds a span and the operations to put in its place. `check.rt` has the last word.

ghost {
  from Rattle.flat.specs.Deciding use CanPlan, CanWrite, Fits, HasTables, IsPlanned, StillWrites
};
ghost {
  from Rattle.flat.specs.Internal.Existing use HasNamed, IsIndexed, ValueExists, VariableExists
};
ghost { from Rattle.flat_ir.types use Kind as Kinds };
ghost { from RattleLemmas.Results use IfErr, IfOk };

use super::check::{is_inner, may_be_inner};
use super::orders::*;
use super::trace::{Span, follow, held};
use super::uses::Uses;
use crate::builder::Builder;
use crate::table::Table;
use flat_ir::*;
use limits::{DECIDING_TRIES, MAX_DECIDED_SPAN, MAX_STEPS_TO_A_SECOND_TEST};

const ORDERS: [Order; 4] = [Order::Less, Order::Equal, Order::Greater, Order::Unordered];

/// Where `Equal` is in `ORDERS`.
const EQUAL_ORDER: usize = 1;

/// The bits of the first three.
const ORDERED: u32 = 7;

/// As an exit, it means the end of the span.
const FALLS: u64 = u64::MAX;

/// A number for each order.
type ByOrder = [u64; 4];

/// A test of the pair.
#[derive(Clone, Copy)]
struct Test {
    condition: u8,
    is_swapped: bool,
}

/// There is no plan now. A span of this length may get one later, unless that is zero.
#[derive(Clone, Copy)]
pub struct Waiting {
    pub len: u32,
}

/// A span of this length may do better.
#[derive(Clone, Copy)]
struct Shorter {
    len: u32,
}

#[derive(Drop)]
pub struct Planner {
    /// The new operations.
    pub fresh: Table<Op>,
    /// What each operation leaves in each order, with a bit for each order in which it does.
    results: Table<(ByOrder, u32)>,
    exits: ByOrder,
    /// The first place that may be free.
    next: u32,
    has_room: bool,
    pub may_wait: bool,
    pub has_waited: bool,
    /// The orders that come to the next operation.
    among: u32,
}

/// The first branch from here on that is followed by another test or by a constant's `Set`.
pub fn next_start(b: &Builder, from: u32) -> u32
    requires { IsIndexed b.now × (length b.now.ops < 2 ^ 31) × (from ≤ length b.now.ops) }
    ensures { from ≤ result }
{
    for position in from..b.position() {
        if b.op(position).kind == Kind::Branch && is_promising(b, position) {
            return position;
        }
    }
    b.position()
}

// Out of line, so that the search for branches stays short.
#[inline(never)]
fn is_promising(b: &Builder, start: u32) -> bool
    requires { IsIndexed b.now × (length b.now.ops < 2 ^ 31) × ValueExists b.now start }
{
    let (first, mut is_straight) = (b.at(start), true);
    for position in start + 1..b.position().min(start + MAX_STEPS_TO_A_SECOND_TEST) {
        let op = b.at(position);
        match op.kind {
            Kind::Nothing | Kind::Constant | Kind::ToFloat => {}
            Kind::Jump | Kind::Label => is_straight = false,
            Kind::Set => {
                return b.op(op.a).kind == Kind::Constant
                    && op.a != ANY
                    && (!is_straight || may_be_settled(b, start, position, op.c));
            }
            Kind::Compare | Kind::Branch => return may_test_pair(b, first, op),
            _ => return false,
        }
    }
    false
}

/// The runs that take the branch skip the `Set` at `position`. So its variable has to come up again
/// in the span, unless nothing reads it or all runs go the same way.
fn may_be_settled(b: &Builder, start: u32, position: u32, variable: Variable) -> bool
    requires {
        IsIndexed b.now
        × (length b.now.ops < 2 ^ 31)
        × ValueExists b.now start
        × ValueExists b.now position
        × VariableExists b.now variable
    }
{
    let first = b.at(start);
    if b.entry(variable).number == NONE
        || !is_unknown(b, first.a, start) && !is_unknown(b, first.b, start)
    {
        return true;
    }
    for later in position + 1..b.position().min(start + MAX_DECIDED_SPAN) {
        let op = b.at(later);
        if !may_be_inner(op.kind) || needs_more(b, first, op, start) {
            return false;
        } else if matches!(op.kind, Kind::Get | Kind::Set) && op.c == variable {
            return true;
        }
    }
    false
}

/// It reads a value from before the span, other than to test the pair.
#[inline(always)]
fn needs_more(b: &Builder, first: Op, op: Op, start: u32) -> bool
    requires { HasNamed b.now first × HasNamed b.now op }
{
    (is_unknown(b, op.a, start) || is_unknown(b, op.b, start))
        && !(matches!(op.kind, Kind::Compare | Kind::Branch) && may_test_pair(b, first, op))
}

fn may_test_pair(b: &Builder, first: Op, op: Op) -> bool
    requires { HasNamed b.now first × HasNamed b.now op }
{
    may_be_like(b, op.a, first.a) && may_be_like(b, op.b, first.b)
        || may_be_like(b, op.a, first.b) && may_be_like(b, op.b, first.a)
}

#[inline(always)]
fn may_be_like(b: &Builder, value: Value, own: Value) -> bool
    requires { ValueExists b.now value × ValueExists b.now own }
{
    let (op, other) = (b.op(value), b.op(own));
    match (op.kind, other.kind) {
        (Kind::Constant, Kind::Constant) => op.c == other.c && op.d == other.d,
        (Kind::ToFloat, Kind::ToFloat) => true,
        _ => value == own,
    }
}

impl Planner {
    pub fn new() -> Planner {
        Planner {
            fresh: Table::new(),
            results: Table::new(),
            exits: [0; 4],
            next: 0,
            has_room: true,
            may_wait: false,
            has_waited: false,
            among: 0,
        }
    }

    /// Leaves the new operations in `fresh`.
    pub fn plan(
        &mut self,
        b: &Builder,
        uses: &Uses,
        start: u32,
        cells: &mut Table<Cell>,
    ) -> Result<Pair, Waiting>
        requires {
            IsIndexed b.now
            × HasTables uses.now b.now
            × ((0 < start) × (start < length b.now.ops) × (length b.now.ops < 2 ^ 31))
        }
        ensures plans { IfOk result λ _. IsPlanned b.now self.new.fresh start }
        ensures waits { IfErr result λ it. start + it.len ≤ length b.now.ops }
    {
        let mut span = longest_span(b, uses, start);
        for _ in 0..DECIDING_TRIES {
            let mut len = self.run_all(&span, uses, cells);
            if len == span.len && self.may_wait && self.keeps_order(&span, uses) {
                self.has_waited = true;
                return Err(Waiting { len });
            } else if len == span.len {
                len = self.write(&span, uses);
            }
            if len == span.len {
                return Ok(span.pair);
            }
            span.len = without_tail(&span, len);
            if span.len < 2 {
                return Err(Waiting { len: 0 });
            }
        }
        Err(Waiting { len: 0 })
    }

    /// Gives the length of a span that every order gets through.
    fn run_all(&mut self, span: &Span<'_>, uses: &Uses, cells: &mut Table<Cell>) -> u32
        requires { CanPlan span.now uses.now }
        ensures { (result ≤ span.now.len) × (length self.new.results ≡ span.now.len) }
    {
        let mut len = span.len;
        self.results.fill(span.len, ([0; 4], 0));
        for order in 0..order_count(span.pair) {
            match follow(span, ORDERS[order], cells) {
                End::Falls => self.exits[order] = FALLS,
                End::Leaves(label) => self.exits[order] = label as u64,
                End::Stops(index) => len = len.min(index),
            }
            if len == span.len {
                self.record(span, uses, cells, order);
            }
        }
        len
    }

    fn record(&mut self, span: &Span<'_>, uses: &Uses, cells: &Table<Cell>, order: usize)
        requires {
            CanPlan span.now uses.now
            × (length self.old.results ≡ span.now.len)
            × (length cells.now ≤ span.now.len)
            × (order < 4)
        }
        ensures { length self.new.results ≡ span.now.len }
    {
        for index in 0..span.len {
            let op = span.op(span.start + index);
            let found = if is_kept_set(span, uses, op) {
                held(span, cells, op.c)
            } else if let Some(Cell::Word(bits)) = cells.find(index) {
                Some(bits)
            } else {
                None
            };
            if let Some(bits) = found {
                let (mut words, orders) = self.results.item(index);
                words[order] = bits;
                self.results.put(index, (words, orders | bit(order as u32)));
            }
        }
    }

    /// Gives the length of the span, or of a shorter one that may do better.
    fn write(&mut self, span: &Span<'_>, uses: &Uses) -> u32
        requires { CanPlan span.now uses.now × (length self.old.results ≡ span.now.len) }
        ensures { (result ≤ span.now.len) × (length self.new.fresh ≡ span.now.len) }
    {
        let mut branches = 0u32;
        self.fresh.fill(span.len, NOTHING);
        self.next = 0;
        self.has_room = true;
        self.among = all_orders(span.pair);
        let early = match self.leave_early(span, uses) {
            Ok(early) => early,
            Err(shorter) => return shorter.len,
        };
        for index in 0..span.len {
            branches += (span.op(span.start + index).kind == Kind::Branch) as u32;
            if !self.stand_in(span, uses, index) {
                return index;
            }
        }
        self.next = self.next.max(after_last_read(span, uses));
        if self.leave(span, uses) + early < branches && self.has_room {
            span.len
        } else {
            0
        }
    }

    /// Whether a variable that is read next after the span says more than yes or no. A later test of it
    /// is then likely to be known on each way.
    fn keeps_order(&self, span: &Span<'_>, uses: &Uses) -> bool
        requires { CanPlan span.now uses.now × (length self.now.results ≡ span.now.len) }
    {
        for index in 0..span.len {
            let (words, orders) = self.results.item(index);
            let op = span.op(span.start + index);
            if tells_order(words, orders)
                && is_kept_set(span, uses, op)
                && self.may_be_read(span.b, op.c, span.end())
            {
                return true;
            }
        }
        false
    }

    /// It follows one way on from each exit. A loop's next turn sets the variable again first.
    /// The low half of `FALLS` is `NONE`.
    fn may_be_read(&self, b: &Builder, variable: Variable, end: u32) -> bool {
        self.exits[..3]
            .iter()
            .any(|&exit| is_read_first(b, variable, end, low(exit)))
    }

    /// Orders that set nothing go first, if they go to one label.
    /// It gives how many tests that took.
    fn leave_early(&mut self, span: &Span<'_>, uses: &Uses) -> Result<u32, Shorter>
        requires can {
            CanWrite span.now uses.now self.old × (length self.old.results ≡ span.now.len)
        }
        requires orders { self.old.among < 16 }
        ensures writes { StillWrites self.old self.new }
        ensures few { IfOk result (λ it. it ≤ 1) × IfErr result (λ it. it.len ≤ span.now.len) }
    {
        let (all, mut setting, mut last_label) = (self.among, 0, 0);
        for index in 0..span.len {
            let op = span.op(span.start + index);
            if is_kept_set(span, uses, op) {
                setting |= self.results.item(index).1;
            } else if op.kind == Kind::Label {
                last_label = index;
            }
        }
        let idle = all & !setting;
        if setting == 0 || idle == 0 || after_last_read(span, uses) > 0 {
            return Ok(0);
        }
        let exit = self.exits[first_of(idle)];
        if having(self.exits, all, exit) != idle {
            return Ok(0);
        } else if exit == FALLS {
            return if last_label > 0 {
                Err(Shorter { len: last_label })
            } else {
                Ok(0)
            };
        }
        let Some(test) = test_for(span.pair, idle, all) else {
            return Ok(0);
        };
        let branch = testing(Kind::Branch, span.pair, test);
        self.add(
            span,
            uses,
            Op {
                c: low(exit),
                ..branch
            },
        );
        self.among = setting;
        Ok(1)
    }

    /// Leaves what this operation left for later, and says whether it could.
    fn stand_in(&mut self, span: &Span<'_>, uses: &Uses, index: u32) -> bool
        requires {
            CanWrite span.now uses.now self.old
            × (length self.old.results ≡ span.now.len)
            × (index < span.now.len)
        }
        ensures { StillWrites self.old self.new }
    {
        let (op, all) = (span.op(span.start + index), self.among);
        let (words, orders) = self.results.item(index);
        if uses.is_read_from(span.start + index, span.end()) {
            if op.kind == Kind::Constant {
                self.fresh.put(index, op);
                return true;
            }
            return orders == all && self.compute_at(span, uses, words, index);
        } else if !is_kept_set(span, uses, op) || orders == 0 || self.is_set(op.c) {
            return true;
        } else if orders != all {
            return false;
        }
        let value = self.compute(span, uses, words);
        let set = marker(Kind::Set, op.c, 0);
        self.add(span, uses, Op { a: value, ..set });
        true
    }

    fn is_set(&self, variable: Variable) -> bool {
        for index in 0..self.fresh.len() {
            let op = self.fresh.item(index);
            if op.kind == Kind::Set && op.c == variable {
                return true;
            }
        }
        false
    }

    /// Puts it in the next place whose value nothing later reads.
    fn add(&mut self, span: &Span<'_>, uses: &Uses, op: Op) -> Value
        requires { CanWrite span.now uses.now self.old }
        ensures { StillWrites self.old self.new }
    {
        let end = span.end();
        while self.next < span.len {
            let (index, position) = (self.next, span.start + self.next);
            self.next += 1;
            if !uses.is_read_from(position, end) {
                self.fresh.put(index, op);
                return position;
            }
        }
        self.has_room = false;
        ANY
    }

    /// The last operation moves to where the old value was.
    fn compute_at(&mut self, span: &Span<'_>, uses: &Uses, words: ByOrder, index: u32) -> bool
        requires { CanWrite span.now uses.now self.old × (index < span.now.len) }
        ensures { StillWrites self.old self.new }
    {
        let value = self.compute(span, uses, words);
        if value < span.start || value >= span.start + index {
            return false;
        }
        let last = self.fresh.item(value - span.start);
        self.fresh.put(value - span.start, NOTHING);
        self.fresh.put(index, last);
        self.next = value - span.start;
        last.kind != Kind::Constant
    }

    /// Starts from the word for equal values, and adds the way to each other.
    fn compute(&mut self, span: &Span<'_>, uses: &Uses, words: ByOrder) -> Value
        requires { CanWrite span.now uses.now self.old }
        ensures { StillWrites self.old self.new }
    {
        let (pair, all) = (span.pair, self.among);
        let ones = having(words, all, 1);
        if ones != 0
            && ones != all
            && ones | having(words, all, 0) == all
            && let Some(test) = test_for(pair, ones, all)
        {
            return self.add(span, uses, testing(Kind::Compare, pair, test));
        }

        let class = class_of(words, all);
        let first = if has(all, EQUAL_ORDER as u32) {
            EQUAL_ORDER
        } else {
            2
        };
        let (base, width) = (words[first], class.max(4));
        let mut left = all & !having(words, all, base);
        let mut sum = if base != 0 || left == 0 {
            self.add(span, uses, constant(base))
        } else {
            ANY
        };
        for later in 0..4 {
            let order = 3 - later;
            if !has(left, order as u32) {
                continue;
            }
            let mut group = having(words, left, words[order]);
            if test_for(pair, group, all).is_none() {
                group = bit(order as u32);
            }
            let Some(test) = test_for(pair, group, all) else {
                self.has_room = false;
                return ANY;
            };
            left &= !group;
            let way = words[order].wrapping_sub(base) & mask(width);
            let last_class = if left == 0 { class } else { width };
            let flag = self.add(span, uses, testing(Kind::Compare, pair, test));
            sum = self.add_way(span, uses, sum, flag, way, width, last_class);
        }
        sum
    }

    fn add_way(
        &mut self,
        span: &Span<'_>,
        uses: &Uses,
        sum: Value,
        flag: Value,
        way: u64,
        width: u8,
        class: u8,
    ) -> Value
        requires { CanWrite span.now uses.now self.old }
        ensures { StillWrites self.old self.new }
    {
        if way == mask(width) && sum != ANY {
            return self.add(span, uses, op(Kind::Alu, width, SUB, class, sum, flag));
        }
        let mut step = flag;
        if way != 1 {
            let factor = self.add(span, uses, constant(way));
            let own_class = if sum == ANY { class } else { width };
            step = self.add(
                span,
                uses,
                op(Kind::Multiply, width, 0, own_class, flag, factor),
            );
        }
        if sum == ANY {
            step
        } else {
            self.add(span, uses, op(Kind::Alu, width, ADD, class, step, sum))
        }
    }

    /// Gives the number of branches.
    fn leave(&mut self, span: &Span<'_>, uses: &Uses) -> u32
        requires { CanWrite span.now uses.now self.old }
        ensures writes { StillWrites self.old self.new }
        ensures few { result < 4 }
    {
        let (pair, exits) = (span.pair, self.exits);
        let mut left = self.among;
        let falls = having(exits, left, FALLS);
        for branches in 0..4 {
            if left == falls {
                return branches;
            }
            let Some((exit, test)) = next_exit(pair, exits, left) else {
                break;
            };
            let Some(test) = test else {
                self.add(span, uses, marker(Kind::Jump, low(exit), 0));
                return branches;
            };
            let branch = testing(Kind::Branch, pair, test);
            self.add(
                span,
                uses,
                Op {
                    c: low(exit),
                    ..branch
                },
            );
            left &= !having(exits, left, exit);
        }
        self.has_room = false;
        0
    }
}

/// It starts at the label, or at `from` if that is `NONE`. A way that goes back may read anything.
fn is_read_first(b: &Builder, variable: Variable, from: u32, mut label: Label) -> bool {
    for position in from..from.saturating_add(MAX_DECIDED_SPAN) {
        let op = b.ops.item_if_any(position, NOTHING);
        match op.kind {
            Kind::Label if op.c == label => label = NONE,
            _ if label != NONE => {}
            Kind::Get | Kind::Set if op.c == variable => return op.kind == Kind::Get,
            Kind::Return => return false,
            Kind::Jump => label = op.c,
            _ => {}
        }
    }
    true
}

fn tells_order(words: ByOrder, orders: u32) -> bool {
    let [less, equal, greater, unordered] = words;
    if orders & ORDERED == ORDERED {
        less != equal && equal != greater && less != greater
    } else {
        less | equal | greater | unordered > 1
    }
}

/// A label that some of these orders go to, and a test for them unless all do.
fn next_exit(pair: Pair, exits: ByOrder, left: u32) -> Option<(u64, Option<Test>)> {
    for order in 0..4 {
        let exit = exits[order];
        if !has(left, order as u32) || exit == FALLS {
            continue;
        }
        let group = having(exits, left, exit);
        if group == left {
            return Some((exit, None));
        } else if let Some(test) = test_for(pair, group, left) {
            return Some((exit, Some(test)));
        }
    }
    None
}

fn longest_span<'a>(b: &'a Builder, uses: &Uses, start: u32) -> Span<'a>
    requires {
        IsIndexed b.now
        × HasTables uses.now b.now
        × ((0 < start) × (start < length b.now.ops) × (length b.now.ops < 2 ^ 31))
    }
    ensures can_plan { CanPlan result uses.now }
    ensures place { (result.b.now ≡ b.now) × (result.start ≡ start) × (0 < result.len) }
{
    let first = b.at(start);
    let mut is_signed = first.x >= LESS;
    let mut end = start + 1;
    while end < b.position().min(start + MAX_DECIDED_SPAN) {
        let op = b.at(end);
        if !is_inner(op, uses, start) {
            break;
        } else if is_unknown(b, op.a, start) || is_unknown(b, op.b, start) {
            if !matches!(op.kind, Kind::Compare | Kind::Branch) || !may_test_pair(b, first, op) {
                break;
            }
            is_signed |= op.x >= LESS;
        }
        end += 1;
    }
    let family = if b.op(first.a).class == FLOAT || b.op(first.b).class == FLOAT {
        Family::Floats
    } else if is_signed {
        Family::Signed
    } else {
        Family::Unsigned
    };
    Span {
        b,
        ops: &b.ops,
        offset: start,
        start,
        len: end - start,
        pair: Pair {
            left: first.a,
            right: first.b,
            width: first.width,
            family,
        },
    }
}

/// It comes from before the span, and isn't a constant.
#[inline(always)]
fn is_unknown(b: &Builder, value: Value, start: u32) -> bool
    requires { ValueExists b.now value }
{
    value < start && b.op(value).kind != Kind::Constant
}

/// Constants at the end are for what follows.
fn without_tail(span: &Span<'_>, mut len: u32) -> u32
    requires { Fits span.now × (len ≤ span.now.len) }
    ensures { result ≤ len }
{
    while len > 0 {
        match span.op(span.start + len - 1).kind {
            Kind::Nothing | Kind::Constant | Kind::ToFloat => len -= 1,
            _ => break,
        }
    }
    len
}

/// Every value that is read later has to be there before the first branch.
fn after_last_read(span: &Span<'_>, uses: &Uses) -> u32
    requires { CanPlan span.now uses.now }
{
    let mut after = 0;
    for index in 0..span.len {
        let position = span.start + index;
        if uses.is_read_from(position, span.end()) && span.op(position).kind != Kind::Constant {
            after = index + 1;
        }
    }
    after
}

#[inline(always)]
fn is_kept_set(span: &Span<'_>, uses: &Uses, op: Op) -> bool
    requires {
        CanPlan span.now uses.now × (op.kind ≡ Kinds.Set → op.c < length span.now.b.now.variables)
    }
{
    op.kind == Kind::Set && uses.is_read_outside(op.c, span.start, span.end())
}

#[inline(always)]
fn order_count(pair: Pair) -> usize
    ensures { result ≤ 4 }
{
    if is_floats(pair.family) { 4 } else { 3 }
}

#[inline(always)]
fn all_orders(pair: Pair) -> u32
    ensures { result < 16 }
{
    if is_floats(pair.family) { 15 } else { 7 }
}

fn first_of(orders: u32) -> usize
    requires { (0 < orders) × (orders < 16) }
    ensures { result < 4 }
{
    orders.trailing_zeros() as usize
}

/// Those of the orders that have this number.
fn having(words: ByOrder, among: u32, word: u64) -> u32 {
    let mut found = 0;
    for order in 0..4 {
        if words[order] == word {
            found |= bit(order as u32);
        }
    }
    found & among
}

fn class_of(words: ByOrder, among: u32) -> u8 {
    let mut all = 0;
    for order in 0..4 {
        if has(among, order as u32) {
            all |= words[order];
        }
    }
    if all < 256 {
        1
    } else if all >> 32 == 0 {
        4
    } else {
        8
    }
}

/// A test that holds in the wanted orders, and in no other of those that matter.
fn test_for(pair: Pair, wanted: u32, among: u32) -> Option<Test> {
    for number in 2 * BELOW..32 {
        let test = Test {
            condition: number / 2,
            is_swapped: number % 2 == 1,
        };
        if test.is_swapped && !is_floats(pair.family) {
            continue;
        }
        if let Some(orders) = holding(pair.family, test)
            && orders & among == wanted
        {
            return Some(test);
        }
    }
    None
}

fn holding(family: Family, test: Test) -> Option<u32> {
    let mut orders = 0;
    for index in 0..4 {
        let order = if test.is_swapped {
            swapped(ORDERS[index])
        } else {
            ORDERS[index]
        };
        if answer(family, order, test.condition)? {
            orders |= bit(index as u32);
        }
    }
    Some(orders)
}

fn testing(kind: Kind, pair: Pair, test: Test) -> Op {
    if test.is_swapped {
        op(kind, pair.width, test.condition, 1, pair.right, pair.left)
    } else {
        op(kind, pair.width, test.condition, 1, pair.left, pair.right)
    }
}

pub fn constant(word: u64) -> Op {
    Op {
        class: class_of([word; 4], 1),
        ..marker(Kind::Constant, low(word), low(word >> 32))
    }
}
