// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Chooses what to keep, going backward.

ghost {
  from Rattle.specializer.specs.Internal.Sweeping use
    AreListedBelow, CanChoose, CanMark, CanStay, CanVisit, Chooses, Covers, HasVariable, IsBelow,
    IsHidden, IsLastArm, IsMarked, IsPure, Keeps, Moves, NeedsAll, NeedsOne, Passes, ReadsBelow,
    ReadsMore, SameSizes, SetsBelow, UsesMore, Visits, if_flag
};
ghost { from Rattle.specializer.types use code-Instruction as Instruction, code-Op as Op };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from native.List use get_elem? as slice_get, get_or };

use crate::code::{CONSTANT, Instruction, Op, PURE, READS_A, READS_B, READS_LIST, Value};
use crate::table::{NONE, Span, Table};
use limits::EXACT_MARKING_ROUNDS;

#[derive(Drop)]
pub struct Plan {
    pub is_used: Table<bool>,
    /// For each variable.
    pub is_read: Table<bool>,
    /// Where an exit from a block or a loop ends up, and the end of a switch. For storage, `NONE`
    /// means that a store was dropped.
    pub leads: Table<u32>,
    /// The outermost loop in which a `Set` of each variable was last dropped.
    dropped_in: Table<u32>,
    /// For a switch, `is_needed` at its end.
    outer: Table<bool>,
}

#[derive(Clone, Copy)]
pub struct Scan {
    /// The target that control gets to from here without doing anything.
    next: u32,
    /// Something is kept between here and the end of the innermost switch.
    is_needed: bool,
    loop_start: u32,
    loop_end: u32,
    is_stale: bool,
    lacks_store: bool,
    /// How often it has gone through this loop again.
    repeats: u32,
}

impl Plan {
    #[never_panics]
    pub fn new() -> Self {
        Plan {
            is_used: Table::new(),
            is_read: Table::new(),
            leads: Table::new(),
            dropped_in: Table::new(),
            outer: Table::new(),
        }
    }
}

#[never_panics]
pub fn choose(
    code: &Table<Instruction>,
    lists: &Table<u32>,
    parameters: u32,
    variables: u32,
    plan: &mut Plan,
)
    requires { CanChoose code.now lists.now parameters variables }
    ensures chooses { Chooses code.now lists.now parameters variables plan.new }
    ensures rows { Covers plan.new (length code.now) }
    ensures variables { variables ≤ length plan.new.is_read }
{
    let len = code.len();
    plan.is_used.reset(len, false);
    plan.is_used.reset(parameters, true);
    plan.is_read.reset(variables, false);
    plan.leads.reset(len, 0);
    plan.dropped_in.reset(variables, NONE);
    plan.outer.grow(len, false);

    let (mut is_open, mut passes) = (true, 0u32);
    while is_open {
        use_all_storage(
            code,
            plan,
            if passes == EXACT_MARKING_ROUNDS {
                len
            } else {
                0
            },
        );
        passes = passes.saturating_add(1);
        is_open = mark(code, lists, plan);
    }
}

/// Then no more stores are dropped.
#[never_panics]
fn use_all_storage(code: &Table<Instruction>, plan: &mut Plan, end: u32)
    requires { (end ≤ length code.now) × (end ≤ length plan.old.is_used) }
    ensures uses { UsesMore code.now plan.old plan.new }
    ensures sizes { SameSizes plan.old plan.new }
{
    for here in 0..end {
        if let Op::Storage = code.item(here).op {
            plan.is_used.put(here, true);
        }
    }
}

/// It goes through an outermost loop again if it finds that it dropped a `Set` too soon, and says
/// whether that happened to a `Store`.
#[never_panics]
fn mark(code: &Table<Instruction>, lists: &Table<u32>, plan: &mut Plan) -> bool
    requires rows { Covers plan.old (length code.now) }
    requires can { CanMark code.now lists.now plan.old }
    ensures passes { Passes code.now lists.now plan.old plan.new result }
    ensures sizes { SameSizes plan.old plan.new }
{
    let mut position = code.len();
    let mut scan = Scan {
        next: NONE,
        is_needed: false,
        loop_start: NONE,
        loop_end: 0,
        is_stale: false,
        lacks_store: false,
        repeats: 0,
    };
    while position > 0 {
        position = visit(code, lists, plan, &mut scan, position - 1);
    }
    scan.lacks_store
}

/// Returns the position after the next one to visit.
#[inline(always)]
#[never_panics]
fn visit(
    code: &Table<Instruction>,
    lists: &Table<u32>,
    plan: &mut Plan,
    scan: &mut Scan,
    here: u32,
) -> u32
    requires rows { Covers plan.old (length code.now) }
    requires inside { (here < length code.now) × (scan.old.loop_end < length code.now) }
    requires can {
        (it : Instruction) → slice_get code.now here ≡ Some it → CanVisit lists.now it plan.old here
    }
    requires sets { SetsBelow code.now (length plan.old.is_read) }
    ensures visits { Visits code.now lists.now plan.old scan.old here plan.new scan.new result }
    ensures sizes { SameSizes plan.old plan.new }
    ensures inside { (result ≤ length code.now) × (scan.new.loop_end < length code.now) }
{
    let it = code.item(here);
    if it.has(PURE) {
        if plan.is_used.item(here) {
            visit_value(it, lists, plan, scan, here);
        }
        return here;
    }
    match it.op {
        Op::Set => visit_set(it, lists, plan, scan, here),
        Op::Store => visit_store(it, code, lists, plan, scan, here),
        Op::Storage => visit_storage(plan, scan, here),
        Op::EndStorage => {}
        Op::Block => leave_block(plan, scan, here),
        Op::EndBlock => enter_block(it, plan, scan, here),
        Op::Loop => return visit_loop(it, code, lists, plan, scan, here),
        Op::EndLoop => enter_loop(it, plan, scan, here),
        Op::Exit => visit_exit(it, plan, scan, here),
        Op::Switch => visit_switch(it, lists, plan, scan, here),
        Op::Case => scan.next = plan.leads.item(it.c),
        Op::EndSwitch => enter_switch(it, plan, scan, here),
        Op::Unreachable => visit_fault(it, code, lists, plan, scan, here),
        _ => keep_step(it, lists, plan, scan, here),
    }
    here
}

#[inline(always)]
#[never_panics]
fn keep_step(it: Instruction, lists: &Table<u32>, plan: &mut Plan, scan: &mut Scan, here: u32)
    requires rows { Covers plan.old (here + 1) }
    requires reads { ReadsBelow here lists.now it }
    ensures moves {
        CanStay it plan.old scan.old here
        → Moves lists.now it plan.old scan.old here plan.new scan.new here
    }
    ensures sizes { SameSizes plan.old plan.new }
    ensures end { scan.new.loop_end ≡ scan.old.loop_end }
{
    keep_row(it, lists, &mut plan.is_used, here);
    scan.next = NONE;
    scan.is_needed = true;
}

#[inline(always)]
#[never_panics]
fn visit_set(it: Instruction, lists: &Table<u32>, plan: &mut Plan, scan: &mut Scan, here: u32)
    requires rows { Covers plan.old (here + 1) }
    requires reads { ReadsBelow here lists.now it }
    requires variable { HasVariable plan.old it.c }
    ensures moves {
        it.op ≡ Op.Set → Moves lists.now it plan.old scan.old here plan.new scan.new here
    }
    ensures sizes { SameSizes plan.old plan.new }
    ensures end { scan.new.loop_end ≡ scan.old.loop_end }
{
    if plan.is_read.item(it.c) {
        keep_step(it, lists, plan, scan, here);
    } else {
        plan.dropped_in.put(it.c, scan.loop_start);
    }
}

#[inline(always)]
#[never_panics]
fn visit_store(
    it: Instruction,
    code: &Table<Instruction>,
    lists: &Table<u32>,
    plan: &mut Plan,
    scan: &mut Scan,
    here: u32,
)
    requires rows { Covers plan.old (length code.now) × (here < length code.now) }
    requires reads { ReadsBelow here lists.now it }
    requires place { IsBelow here it.a }
    ensures moves {
        it.op ≡ Op.Store
        → slice_get code.now here ≡ Some it
        → Visits code.now lists.now plan.old scan.old here plan.new scan.new here
    }
    ensures sizes { SameSizes plan.old plan.new }
    ensures end { scan.new.loop_end ≡ scan.old.loop_end }
{
    if is_hidden(code, &plan.is_used, it.a) {
        plan.leads.put(it.a, NONE);
    } else {
        keep_step(it, lists, plan, scan, here);
    }
}

#[inline]
#[never_panics]
fn enter_block(it: Instruction, plan: &mut Plan, scan: &mut Scan, here: u32)
    requires { Covers plan.old (it.c + 1) }
    ensures moves {
        (lists : List ℕ)
        → it.op ≡ Op.EndBlock
        → Moves lists it plan.old scan.old here plan.new scan.new here
    }
    ensures sizes { SameSizes plan.old plan.new }
    ensures end { scan.new.loop_end ≡ scan.old.loop_end }
{
    if scan.next == NONE {
        scan.next = it.c;
    }
    plan.leads.put(it.c, scan.next);
}

#[inline]
#[never_panics]
fn leave_block(plan: &Plan, scan: &mut Scan, here: u32)
    requires { Covers plan.now (here + 1) }
    ensures moves {
        (lists : List ℕ) (it : Instruction)
        → it.op ≡ Op.Block
        → Moves lists it plan.now scan.old here plan.now scan.new here
    }
    ensures end { scan.new.loop_end ≡ scan.old.loop_end }
{
    scan.is_needed |= plan.is_used.item(here);
    if scan.next == here {
        scan.next = NONE;
    }
}

#[inline]
#[never_panics]
fn enter_switch(it: Instruction, plan: &mut Plan, scan: &mut Scan, here: u32)
    requires { Covers plan.old (it.c + 1) }
    ensures moves {
        (lists : List ℕ)
        → it.op ≡ Op.EndSwitch
        → Moves lists it plan.old scan.old here plan.new scan.new here
    }
    ensures sizes { SameSizes plan.old plan.new }
    ensures end { scan.new.loop_end ≡ scan.old.loop_end }
{
    plan.leads.put(it.c, scan.next);
    plan.outer.put(it.c, scan.is_needed);
    scan.is_needed = false;
}

#[inline]
#[never_panics]
fn visit_switch(it: Instruction, lists: &Table<u32>, plan: &mut Plan, scan: &mut Scan, here: u32)
    requires rows { Covers plan.old (here + 1) }
    requires reads { ReadsBelow here lists.now it }
    ensures moves {
        it.op ≡ Op.Switch → Moves lists.now it plan.old scan.old here plan.new scan.new here
    }
    ensures sizes { SameSizes plan.old plan.new }
    ensures end { scan.new.loop_end ≡ scan.old.loop_end }
{
    let is_used = plan.is_used.item(here);
    if scan.is_needed | is_used | (it.b < 2) {
        keep_step(it, lists, plan, scan, here);
    } else {
        scan.is_needed = plan.outer.item(here);
    }
}

/// A last arm that only faults doesn't keep its switch.
#[inline]
#[never_panics]
fn visit_fault(
    it: Instruction,
    code: &Table<Instruction>,
    lists: &Table<u32>,
    plan: &mut Plan,
    scan: &mut Scan,
    here: u32,
)
    requires rows { Covers plan.old (length code.now) × (here < length code.now) }
    requires reads { ReadsBelow here lists.now it }
    ensures moves {
        it.op ≡ Op.Unreachable
        → slice_get code.now here ≡ Some it
        → Visits code.now lists.now plan.old scan.old here plan.new scan.new here
    }
    ensures sizes { SameSizes plan.old plan.new }
    ensures end { scan.new.loop_end ≡ scan.old.loop_end }
{
    if is_last_arm(code, here) {
        plan.is_used.put(here, true);
        scan.next = NONE;
    } else {
        keep_step(it, lists, plan, scan, here);
    }
}

#[inline(always)]
#[never_panics]
fn visit_value(it: Instruction, lists: &Table<u32>, plan: &mut Plan, scan: &mut Scan, here: u32)
    requires rows { Covers plan.old (here + 1) }
    requires can { CanVisit lists.now it plan.old here }
    ensures moves {
        IsPure it
        → IsMarked plan.old here
        → Moves lists.now it plan.old scan.old here plan.new scan.new here
    }
    ensures sizes { SameSizes plan.old plan.new }
    ensures end { scan.new.loop_end ≡ scan.old.loop_end }
{
    match it.op {
        Op::Get => keep_get(it, lists, plan, scan, here),
        _ => keep_step(it, lists, plan, scan, here),
    }
}

#[inline(always)]
#[never_panics]
fn keep_get(it: Instruction, lists: &Table<u32>, plan: &mut Plan, scan: &mut Scan, here: u32)
    requires rows { Covers plan.old (here + 1) }
    requires reads { ReadsBelow here lists.now it }
    requires variable { HasVariable plan.old it.c }
    ensures moves {
        it.op ≡ Op.Get → Moves lists.now it plan.old scan.old here plan.new scan.new here
    }
    ensures sizes { SameSizes plan.old plan.new }
    ensures end { scan.new.loop_end ≡ scan.old.loop_end }
{
    let is_read = plan.is_read.item(it.c);
    let dropped_in = plan.dropped_in.item(it.c);
    scan.is_stale |= !is_read & (dropped_in == scan.loop_start);
    plan.is_read.put(it.c, true);
    keep_row(it, lists, &mut plan.is_used, here);
    scan.next = NONE;
    scan.is_needed = true;
}

/// It stays, and its mark says whether anything else uses it.
#[inline]
#[never_panics]
fn visit_storage(plan: &mut Plan, scan: &mut Scan, here: u32)
    requires { Covers plan.old (here + 1) }
    ensures moves {
        (lists : List ℕ) (it : Instruction)
        → it.op ≡ Op.Storage
        → Moves lists it plan.old scan.old here plan.new scan.new here
    }
    ensures sizes { SameSizes plan.old plan.new }
    ensures end { scan.new.loop_end ≡ scan.old.loop_end }
{
    let (is_used, leads) = (plan.is_used.item(here), plan.leads.item(here));
    if is_used & (leads == NONE) {
        scan.lacks_store = true;
        plan.leads.put(here, 0);
    }
    scan.next = NONE;
    scan.is_needed = true;
}

#[inline]
#[never_panics]
fn enter_loop(it: Instruction, plan: &mut Plan, scan: &mut Scan, here: u32)
    requires { Covers plan.old (it.c + 1) }
    ensures moves {
        (lists : List ℕ)
        → it.op ≡ Op.EndLoop
        → Moves lists it plan.old scan.old here plan.new scan.new here
    }
    ensures sizes { SameSizes plan.old plan.new }
    ensures end { (scan.new.loop_end ≡ scan.old.loop_end) ⊎ (scan.new.loop_end ≡ here) }
{
    if scan.loop_start == NONE {
        scan.loop_start = it.c;
        scan.loop_end = here;
        scan.is_stale = false;
    }
    plan.leads.put(it.c, it.c);
    scan.next = it.c;
    scan.is_needed = true;
}

#[inline]
#[never_panics]
fn visit_loop(
    it: Instruction,
    code: &Table<Instruction>,
    lists: &Table<u32>,
    plan: &mut Plan,
    scan: &mut Scan,
    here: u32,
) -> u32
    requires rows { Covers plan.old (here + 1) }
    requires reads { ReadsBelow here lists.now it }
    requires end {
        (scan.old.loop_end < length plan.old.is_used) × (scan.old.loop_end < length code.now)
    }
    requires sets { SetsBelow code.now (length plan.old.is_read) }
    ensures moves {
        it.op ≡ Op.Loop → Moves lists.now it plan.old scan.old here plan.new scan.new result
    }
    ensures sizes { SameSizes plan.old plan.new }
    ensures end { scan.new.loop_end ≡ scan.old.loop_end }
    ensures next { (result ≡ here) ⊎ (result ≤ scan.old.loop_end + 1) }
{
    if scan.loop_start != here {
        keep_step(it, lists, plan, scan, here);
        return here;
    }
    scan.loop_start = NONE;
    scan.is_needed = true;
    if scan.is_stale {
        scan.repeats = scan.repeats.saturating_add(1);
        let last = if scan.repeats < EXACT_MARKING_ROUNDS {
            0
        } else {
            scan.loop_end
        };
        read_all_set(code, &mut plan.is_read, here, last);
        return plan.is_used.after(scan.loop_end, 1);
    }
    keep_row(it, lists, &mut plan.is_used, here);
    scan.next = NONE;
    scan.repeats = 0;
    here
}

/// Then the loop keeps each `Set`, so the next time through it is the last.
#[never_panics]
fn read_all_set(code: &Table<Instruction>, is_read: &mut Table<bool>, start: u32, end: u32)
    requires rows { end ≤ length code.now }
    requires sets { SetsBelow code.now (length is_read.old) }
    ensures more { ReadsMore is_read.old is_read.new }
    ensures size { length is_read.new ≡ length is_read.old }
{
    for here in start..end {
        let it = code.item(here);
        if let Op::Set = it.op {
            is_read.put(it.c, true);
        }
    }
}

#[inline]
#[never_panics]
fn visit_exit(it: Instruction, plan: &mut Plan, scan: &mut Scan, here: u32)
    requires rows { Covers plan.old (here + 1) }
    requires target { (it.c < here) × (get_or plan.old.leads it.c 0 < here) }
    ensures moves {
        (lists : List ℕ)
        → it.op ≡ Op.Exit
        → Moves lists it plan.old scan.old here plan.new scan.new here
    }
    ensures sizes { SameSizes plan.old plan.new }
    ensures end { scan.new.loop_end ≡ scan.old.loop_end }
{
    let target = plan.leads.item(it.c);
    if target == scan.next {
        plan.is_used.put(here, false);
        return;
    }
    plan.is_used.put(here, true);
    plan.is_used.put(target, true);
    scan.next = target;
    scan.is_needed = true;
}

#[inline(always)]
#[never_panics]
fn keep_row(it: Instruction, lists: &Table<u32>, is_used: &mut Table<bool>, here: u32)
    requires row { here < length is_used.old }
    requires reads { ReadsBelow here lists.now it }
    ensures keeps { Keeps lists.now it here is_used.old is_used.new }
    ensures size { length is_used.new ≡ length is_used.old }
{
    is_used.put(here, true);
    need(is_used, operand(it, READS_A, it.a));
    need(is_used, operand(it, READS_B, it.b));
    if it.has(READS_LIST) {
        need_all(is_used, lists, it.list());
    }
}

#[inline(always)]
#[total]
fn operand(it: Instruction, flag: u8, value: Value) -> Value
    ensures { result ≡ if_flag it flag value }
{
    if it.has(flag) { value } else { NONE }
}

#[inline(always)]
#[never_panics]
fn need(is_used: &mut Table<bool>, value: Value)
    requires { IsBelow (length is_used.old) value }
    ensures needs { NeedsOne value is_used.old is_used.new }
    ensures size { length is_used.new ≡ length is_used.old }
{
    if value < CONSTANT {
        is_used.put(value, true);
    }
}

#[inline]
#[never_panics]
fn need_all(is_used: &mut Table<bool>, lists: &Table<u32>, list: Span)
    requires { AreListedBelow (length is_used.old) lists.now list.start list.len }
    ensures needs { NeedsAll lists.now list is_used.old is_used.new }
    ensures size { length is_used.new ≡ length is_used.old }
{
    for index in list.start..list.start + list.len {
        need(is_used, lists.item(index));
    }
}

/// Whether the value is storage that nothing uses.
#[inline]
#[never_panics]
fn is_hidden(code: &Table<Instruction>, is_used: &Table<bool>, value: Value) -> bool
    requires rows { length code.now ≤ length is_used.now }
    requires value { IsBelow (length code.now) value }
    ensures hidden { IsTrue result → IsHidden code.now is_used.now value }
    ensures inside { IsTrue result → value < length code.now }
{
    if value >= CONSTANT || is_used.item(value) {
        return false;
    }
    matches!(code.item(value).op, Op::Storage)
}

/// Whether the instruction is all of a switch's last arm, and there are others.
#[never_panics]
fn is_last_arm(code: &Table<Instruction>, here: u32) -> bool
    requires { here < length code.now }
    ensures { IsTrue result → IsLastArm code.now here }
{
    if here < 2 {
        return false;
    }
    // A function may end with it.
    let Some(next) = code.find(code.after(here, 1)) else {
        return false;
    };
    let (before, case) = (code.item(here - 2), code.item(here - 1));
    match (before.op, case.op, next.op) {
        (Op::Switch, _, _) => false,
        (_, Op::Case, Op::EndSwitch) => true,
        _ => false,
    }
}
