// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds the stores that may be pushes and the loads that may be pops. It is a search, whose plan
//! is checked.

use crate::plan::{Mark, Marks, Plan, Stance, loaded_from, raises_rsp, stored_to};
use crate::shift::RED_ZONE;
use x64::{Inst, Op};
use x64_asm::Item;

fn operation(items: &[Item], index: usize) -> Option<Op> {
    match items.get(index) {
        Some(
            Item::Inst {
                inst: Inst::Op { op, .. },
            },
        ) => Some(*op),
        _ => None,
    }
}

fn is_framed(marks: &[Mark], index: usize) -> bool {
    matches!(marks.get(index), Some(mark) if matches!(mark.stance, Stance::Framed))
}

/// How many items from `first` on store to the frame's words, from the top down.
fn count_stores(items: &[Item], marks: &[Mark], first: usize, top: u32) -> usize
    ensures { (8 * result ≤ top) × (0 < result → first + result ≤ length items.now) }
{
    let mut height = top;
    for index in first..items.len() {
        let distance = operation(items, index).and_then(stored_to);
        if height < 8 || distance != Some(height - 8) || !is_framed(marks, index + 1) {
            return index - first;
        }
        height -= 8;
    }
    0
}

fn push_from(marks: &mut [Mark], first: usize, count: usize, top: u32)
    requires { (0 < count) × (first + count ≤ length marks.old) × (8 * count ≤ top) }
{
    let mut height = top;
    marks[first].stance = Stance::Bare;
    for index in 1..count {
        height -= 8;
        let is_popping = false;
        marks[first + index].stance = Stance::Stacking { is_popping, height };
    }
}

/// A function that pushes checks the stack first, which takes one more instruction.
fn repays_check(count: usize, top: u32) -> bool {
    count >= if top < RED_ZONE { 3 } else { 2 }
}

fn set_label(plan: &mut Plan, items: &[Item], index: usize)
    requires { index < length items.now }
    ensures { plan.new.marks ≡ plan.old.marks }
{
    let (here, next) = (plan.mark(index), plan.mark(index + 1));
    if let Item::Here { label } = items[index] {
        if (label.id as usize) < plan.labels.len() {
            plan.labels[label.id as usize] = Marks { here, next };
        }
    }
}

/// The item is a label, after which the frame is made.
fn push_after(plan: &mut Plan, items: &[Item], index: usize, top: u32) -> bool
    requires { (index < length items.now) × (length items.now < length plan.old.marks) }
    ensures { length plan.new.marks ≡ length plan.old.marks }
{
    let is_entry = index == 1 && is_framed(&plan.marks, 1);
    let is_bare = matches!(plan.mark(index).stance, Stance::Bare);
    if !(is_entry || is_bare) || !is_framed(&plan.marks, index + 1) {
        return false;
    }
    let count = count_stores(items, &plan.marks, index + 1, top);
    if count == 0 || (plan.is_checked && !repays_check(count, top)) {
        return false;
    }
    plan.marks[index].stance = Stance::Bare;
    push_from(&mut plan.marks, index + 1, count, top);
    set_label(plan, items, index);
    true
}

/// The item unmakes the frame.
fn pop_before(plan: &mut Plan, items: &[Item], index: usize, top: u32) -> bool
    requires {
        (0 < index) × (index < length items.now) × (length items.now < length plan.old.marks)
    }
    ensures { length plan.new.marks ≡ length plan.old.marks }
{
    let mut end = index;
    if let Item::Inst {
        inst: Inst::Vzeroupper,
    } = items[index - 1]
    {
        end = index - 1;
    }

    let (mut first, mut height) = (end, top);
    while first > 1 && height >= 8 && is_framed(&plan.marks, first - 1) {
        if operation(items, first - 1).and_then(loaded_from) != Some(height - 8) {
            break;
        }
        if first < end {
            let is_popping = true;
            plan.marks[first].stance = Stance::Stacking { is_popping, height };
        }
        first -= 1;
        height -= 8;
    }
    if first == end {
        return false;
    }
    plan.marks[end].stance = Stance::Bare;
    plan.marks[index].stance = Stance::Bare;
    true
}

/// The same plan, with a mark for each item and label.
fn written_out(plan: &Plan, items: usize, labels: usize) -> Plan
    requires { items < 2 ^ 30 }
    ensures { length result.marks ≡ items + 1 }
{
    let mut marks = Vec::with_capacity(items + 1);
    for index in 0..items + 1 {
        marks.push(plan.mark(index));
    }
    let framed = Marks {
        here: plan.mark(0),
        next: plan.mark(0),
    };
    Plan {
        is_checked: plan.is_checked,
        marks,
        labels: if plan.labels.is_empty() {
            vec![framed; labels]
        } else {
            plan.labels.clone()
        },
    }
}

/// The plan with pushes and pops, if the items allow any.
pub fn search(items: &[Item], labels: usize, plan: &Plan, top: u32) -> Option<Plan>
    requires { length items.now < 2 ^ 30 }
{
    let mut found = written_out(plan, items.len(), labels);
    let mut has_changed = false;
    for index in 1..items.len() {
        let changes = match items[index] {
            Item::Here { .. } => push_after(&mut found, items, index, top),
            Item::Inst {
                inst: Inst::Op { op, .. },
            } if raises_rsp(op) && is_framed(&found.marks, index) => {
                pop_before(&mut found, items, index, top)
            }
            _ => false,
        };
        has_changed = has_changed || changes;
    }
    if has_changed { Some(found) } else { None }
}
