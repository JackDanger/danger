// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Copies what is kept to the store, under new numbers.

ghost {
  from Rattle.specializer.specs.Internal.Compacting use
    Adding, AreRanks, CanCompact, CanMove, Copies, Copying, Decides, HasSwitch, IsMoved, IsRanked,
    MeasuresRow, MovesList, MovesTarget, SameTables, anew, ends_unused
};
ghost { from Rattle.specializer.specs.Internal.Sweeping use AreListedBelow };
ghost { from Rattle.specializer.specs.Internal.Tables use has_flag, op_of };
ghost { from Rattle.specializer.types use code-Op as Kind };
ghost { from Rattle.specializer_passes.specs.Nested use names_variable };
ghost { from native.List use get_or };

use crate::code::{
    CLOSES, CONSTANT, Code, Instruction, NO_CODE, Op, READS_A, READS_B, READS_LIST, Store, Value,
};
use crate::sweep::mark::Plan;
use crate::table::{Span, Table};

#[derive(Drop)]
pub struct Numbers {
    /// How many instructions are kept before each position so far.
    pub instructions: Table<u32>,
    pub variables: Table<u32>,
}

/// What is measured on the way.
#[derive(Clone, Copy)]
struct Measures {
    free: u32,
    has_loop: bool,
    has_returned: bool,
    returns_early: bool,
}

#[never_panics]
pub fn compact(
    source: &Table<Instruction>,
    plan: &Plan,
    numbers: &mut Numbers,
    store: &mut Store<'_>,
) -> Code
    requires rows { length source.now ≤ length plan.now.is_used }
    requires can { CanCompact source.now plan.now numbers.old.variables store.old }
    ensures copies { Copies source.now plan.now numbers.old.variables store.old store.new result }
    ensures adds { Adding source.now store.old store.new }
    ensures start { result.instructions.start ≡ length store.old.instructions }
    ensures end {
        result.instructions.start + result.instructions.len ≡ length store.new.instructions
    }
    ensures others { SameTables store.old store.new }
    ensures lists { length store.new.lists ≡ length store.old.lists }
    ensures short { length store.new.instructions < 2 ^ 32 }
{
    let start = store.instructions.len();
    let mut measures = Measures {
        free: 0,
        has_loop: false,
        has_returned: false,
        returns_early: false,
    };
    let first = copy_unmoved(source, plan, numbers, store, &mut measures);

    let mut count = first;
    for here in first..source.len() {
        numbers.instructions.push(count);
        let it = source.item(here);
        if !is_kept(it, source, &plan.is_used, here) {
            continue;
        }
        if it.has(READS_LIST) {
            move_list(it.list(), &numbers.instructions, &mut store.lists);
        }
        store.instructions.push(moved(it, &plan.leads, numbers));
        measures = measure(measures, it, plan.is_used.item(here));
        count += 1;
    }
    let len = store.instructions.len() - start;
    Code {
        instructions: Span { start, len },
        size: count - measures.free,
        has_loop: measures.has_loop,
        returns_early: measures.returns_early,
        ..NO_CODE
    }
}

/// Up to the first row that goes or gets another target, each number is the position itself. Gives
/// how many rows that is.
#[inline(always)]
#[never_panics]
fn copy_unmoved(
    source: &Table<Instruction>,
    plan: &Plan,
    numbers: &mut Numbers,
    store: &mut Store<'_>,
    measures: &mut Measures,
) -> u32
    requires rows { length source.now ≤ length plan.now.is_used }
    requires can { CanCompact source.now plan.now numbers.old.variables store.old }
    requires free { measures.old.free ≡ 0 }
    ensures copies {
        SameTables store.old store.new
        × Copying source.now plan.now numbers.old.variables store.old store.new result result
            measures.new numbers.new.instructions
        × (numbers.new.variables ≡ numbers.old.variables)
        × (length store.new.lists ≡ length store.old.lists)
        × Adding source.now store.old store.new
        × (length store.old.instructions ≤ length store.new.instructions)
        × (measures.new.free ≤ result)
    }
    ensures inside { result ≤ length source.now }
{
    numbers.instructions.clear();
    for here in 0..source.len() {
        let it = source.item(here);
        if !is_kept(it, source, &plan.is_used, here) {
            return here;
        }
        if !keeps_target(it, &plan.leads, &numbers.variables) {
            return here;
        }
        numbers.instructions.push(here);
        store.instructions.push(it);
        *measures = measure(*measures, it, plan.is_used.item(here));
    }
    source.len()
}

#[inline(always)]
#[never_panics]
fn keeps_target(it: Instruction, leads: &Table<u32>, variables: &Table<u32>) -> bool
    requires variable { names_variable (op_of it.op) ≡ true → it.c < length variables.now }
    requires target { it.op ≡ Kind.Exit → it.c < length leads.now }
    ensures variable {
        result ≡ true → names_variable (op_of it.op) ≡ true → get_or variables.now it.c 0 ≡ it.c
    }
    ensures target { result ≡ true → it.op ≡ Kind.Exit → get_or leads.now it.c 0 ≡ it.c }
{
    match it.op {
        Op::Get => variables.item(it.c) == it.c,
        Op::Set => variables.item(it.c) == it.c,
        Op::Exit => leads.item(it.c) == it.c,
        _ => true,
    }
}

/// Storage stays, an end goes as its start does, and so does a fault at the end of a switch.
#[inline(always)]
#[never_panics]
fn is_kept(it: Instruction, source: &Table<Instruction>, is_used: &Table<bool>, here: u32) -> bool
    requires row { here < length is_used.now }
    requires start { has_flag it 16 ≡ true → it.c < length is_used.now }
    requires next { (here < length source.now) × HasSwitch source.now is_used.now (here + 1) }
    ensures { Decides source.now is_used.now it here result }
{
    if it.has(CLOSES) {
        return match it.op {
            Op::EndStorage => true,
            _ => is_used.item(it.c),
        };
    }
    match it.op {
        Op::Storage => true,
        Op::Unreachable => {
            is_used.item(here) & !ends_dropped(source, is_used, source.after(here, 1))
        }
        _ => is_used.item(here),
    }
}

/// The last row has none after it.
#[never_panics]
fn ends_dropped(source: &Table<Instruction>, is_used: &Table<bool>, position: u32) -> bool
    requires { HasSwitch source.now is_used.now position }
    ensures { result ≡ ends_unused source.now is_used.now position }
{
    if position >= source.len() {
        return false;
    }
    let it = source.item(position);
    match it.op {
        Op::EndSwitch => !is_used.item(it.c),
        _ => false,
    }
}

#[inline(always)]
#[never_panics]
fn measure(mut measures: Measures, it: Instruction, is_used: bool) -> Measures
    requires { measures.free + 1 < 2 ^ 32 }
    ensures tracks { MeasuresRow measures it result }
    ensures free { result.free ≤ measures.free + 1 }
{
    let follows = measures.has_returned;
    match it.op {
        Op::EndStorage => {}
        _ => measures.returns_early |= follows,
    }
    match it.op {
        Op::Get | Op::Set | Op::Field => measures.free += 1,
        Op::Storage => measures.free += !is_used as u32,
        Op::Return => measures.has_returned = true,
        Op::Loop => measures.has_loop = true,
        _ => measures.free += it.has(CLOSES) as u32,
    }
    measures
}

#[inline(always)]
#[never_panics]
fn moved(it: Instruction, leads: &Table<u32>, numbers: &Numbers) -> Instruction
    requires { CanMove it leads.now numbers.now }
    ensures { IsMoved it leads.now numbers.now result }
{
    let earlier = &numbers.instructions;
    let c = moved_target(it, leads, numbers);
    let a = moved_operand(it, READS_A, it.a, earlier);
    let b = moved_operand(it, READS_B, it.b, earlier);
    Instruction { a, b, c, ..it }
}

#[inline(always)]
#[never_panics]
fn moved_target(it: Instruction, leads: &Table<u32>, numbers: &Numbers) -> u32
    requires { CanMove it leads.now numbers.now }
    ensures { MovesTarget it leads.now numbers.now result }
{
    if it.has(CLOSES) {
        return numbers.instructions.item(it.c);
    }
    match it.op {
        Op::Get => numbers.variables.item(it.c),
        Op::Set => numbers.variables.item(it.c),
        Op::Exit => numbers.instructions.item(leads.item(it.c)),
        _ => it.c,
    }
}

#[inline(always)]
#[never_panics]
fn moved_operand(it: Instruction, flag: u8, value: Value, earlier: &Table<u32>) -> Value
    requires { has_flag it flag ≡ true → IsRanked earlier.now value }
    ensures {
        (test : ℕ → Bool)
        → AreRanks test earlier.now
        → result ≡ cond (has_flag it flag) (anew test value) value
    }
{
    if it.has(flag) {
        renumbered(value, earlier)
    } else {
        value
    }
}

#[inline(always)]
#[never_panics]
fn renumbered(value: Value, earlier: &Table<u32>) -> Value
    requires { IsRanked earlier.now value }
    ensures { (test : ℕ → Bool) → AreRanks test earlier.now → result ≡ anew test value }
{
    if value < CONSTANT {
        earlier.item(value)
    } else {
        value
    }
}

/// Nothing else refers to a new instruction's list, so that changes in place.
#[inline]
#[never_panics]
fn move_list(list: Span, earlier: &Table<u32>, lists: &mut Table<u32>)
    requires { AreListedBelow (length earlier.now) lists.old list.start list.len }
    ensures moves { MovesList list earlier.now lists.old lists.new }
    ensures below {
        (index : ℕ) → index < list.start → get_or lists.new index 0 ≡ get_or lists.old index 0
    }
    ensures size { length lists.new ≡ length lists.old }
{
    for index in list.start..list.start + list.len {
        let value = renumbered(lists.item(index), earlier);
        lists.put(index, value);
    }
}
