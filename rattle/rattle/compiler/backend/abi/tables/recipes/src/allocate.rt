// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Picks where each step's result goes. The first cells are the registers, and the rest are slots.

ghost { from Rattle.limits.specs.TheConstants use MAX_OFFSET };
ghost {
  from Rattle.recipes.specs.Cells use
    AreAtMost, AreClosed, AreReserved, Each, IfNode, IsSet as IsSet_, Outlast, OwnSlots, Sets,
    TakeTurns, at, numbered
};
ghost { from RattleLemmas.Options use IfSome };
ghost { from native.List use set };

use crate::few::fill;
use crate::format::REGISTERS;
use crate::graph::Value;
use crate::nodes::Nodes;
use crate::plan::needed_node;
use limits::MAX_OFFSET;

/// Gives the last step that uses each node. `roots` last until the end.
pub fn find_last_uses(nodes: &Nodes, needed: &[bool], roots: &[Value], last: &mut Vec<usize>)
    requires size { length needed.now ≤ length nodes.now }
    requires closed { AreClosed nodes.now needed.now 0 × Each (IsSet_ needed.now) roots.now }
    ensures size { length last.new ≡ length needed.now }
    ensures bound { AreAtMost last.new (length needed.now) }
    ensures uses { Outlast nodes.now needed.now last.new (length needed.now) }
    ensures roots { Each (λ root. length needed.now ≤ at last.new root) roots.now }
{
    fill(last, 0, needed.len());
    for index in 0..needed.len() {
        note_uses(nodes, needed, index, last);
    }
    set_all(last, roots, needed.len());
}

fn note_uses(nodes: &Nodes, needed: &[bool], index: usize, last: &mut Vec<usize>)
    requires sizes {
        index < length needed.now
        × length needed.now ≤ length nodes.now
        × (length last.old ≡ length needed.now)
    }
    requires closed { AreClosed nodes.now needed.now 0 }
    requires bound { AreAtMost last.old index }
    requires uses { Outlast nodes.now needed.now last.old index }
    ensures size { length last.new ≡ length last.old }
    ensures bound { AreAtMost last.new index }
    ensures uses { Outlast nodes.now needed.now last.new (index + 1) }
{
    if let Some(node) = needed_node(nodes, needed, index) {
        set_one(last, node.subject, index);
        set_all(last, node.inputs, index);
    }
}

fn set_all(numbers: &mut Vec<usize>, values: &[Value], number: usize)
    requires { Each (λ index. index < length numbers.old) values.now }
    ensures { Sets values.now number numbers.old numbers.new }
{
    for value in values {
        set_one(numbers, *value, number);
    }
}

fn set_one(numbers: &mut Vec<usize>, value: Value, number: usize)
    requires { IfNode (λ index. index < length numbers.old) value }
    ensures { numbers.new ≡ numbered numbers.old value number }
{
    if let Value::Node(index) = value {
        numbers[index] = number;
    }
}

/// Gives each needed node a cell, and says how many cells there are. `kept` get the first slots.
pub fn allocate(needed: &[bool], last: &[usize], kept: &[Value], cells: &mut Vec<usize>) -> usize
    requires sizes {
        length needed.now ≤ MAX_OFFSET
        × length kept.now ≤ MAX_OFFSET
        × (length last.now ≡ length needed.now)
    }
    requires bound { AreAtMost last.now (length needed.now) }
    requires kept { Each (IsSet_ needed.now) kept.now }
    ensures size { length cells.new ≡ length needed.now }
    ensures turns { TakeTurns needed.now cells.new last.now result (length needed.now) }
{
    fill(cells, 0, needed.len());
    let mut count = give_slots(kept, cells);

    // For each register, the first step that may write it.
    let mut free_from = [0; REGISTERS];
    for index in 0..needed.len() {
        count = give_cell(needed, last, index, cells, &mut free_from, count);
    }
    count
}

fn give_slots(kept: &[Value], cells: &mut Vec<usize>) -> usize
    requires size { length kept.now ≤ MAX_OFFSET }
    requires kept { Each (λ index. index < length cells.old) kept.now }
    requires none { OwnSlots cells.old 0 }
    ensures size { length cells.new ≡ length cells.old }
    ensures count { result ≤ 32 + length kept.now }
    ensures slots { OwnSlots cells.new result }
{
    let mut count = 0;
    for value in kept {
        let slot = count.max(REGISTERS);
        set_one(cells, *value, slot);
        count = slot + 1;
    }
    count
}

/// Gives the new count.
fn give_cell(
    needed: &[bool],
    last: &[usize],
    index: usize,
    cells: &mut Vec<usize>,
    free_from: &mut [usize],
    count: usize,
) -> usize
    requires sizes {
        index < length needed.now
        × length needed.now ≤ MAX_OFFSET
        × (length last.now ≡ length needed.now)
        × (length cells.old ≡ length needed.now)
        × (length free_from.old ≡ 32)
        × count ≤ 32 + MAX_OFFSET + index
    }
    requires bound { AreAtMost last.now (length needed.now) }
    requires slots { OwnSlots cells.old count }
    requires turns { TakeTurns needed.now cells.old last.now count index }
    requires reserved { AreReserved needed.now cells.old last.now free_from.old index }
    ensures sizes {
        (length cells.new ≡ length cells.old) × result ≤ 32 + MAX_OFFSET + (index + 1)
    }
    ensures slots { OwnSlots cells.new result }
    ensures turns { TakeTurns needed.now cells.new last.now result (index + 1) }
    ensures reserved { AreReserved needed.now cells.new last.now free_from.new (index + 1) }
{
    if is_settled(needed, cells.as_slice(), index) {
        return count;
    }
    match take_register(free_from, index, last[index].max(index) + 1) {
        Some(register) => {
            cells[index] = register;
            count.max(register + 1)
        }
        None => {
            let slot = count.max(REGISTERS);
            cells[index] = slot;
            slot + 1
        }
    }
}

/// Whether it needs no cell, or has its slot.
#[inline(always)]
fn is_settled(needed: &[bool], cells: &[usize], index: usize) -> bool
    requires { index < length needed.now × index < length cells.now }
    ensures { result ≡ true → IsSet_ needed.now index → 32 ≤ at cells.now index }
{
    !needed[index] || cells[index] >= REGISTERS
}

/// Takes one that is free at this step.
fn take_register(free_from: &mut [usize], step: usize, until: usize) -> Option<usize>
    ensures taken {
        IfSome result λ it.
          it < length free_from.old
          × at free_from.old it ≤ step
          × (free_from.new ≡ set free_from.old it until)
    }
    ensures none { result ≡ None → free_from.new ≡ free_from.old }
{
    for register in 0..free_from.len() {
        if free_from[register] <= step {
            free_from[register] = until;
            return Some(register);
        }
    }
    None
}
