// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes the steps that lead to some values.

ghost { from Rattle.limits.specs.TheConstants use MAX_OFFSET };
ghost {
  from Rattle.recipes.specs.Cells use
    AreClosed, Each, IfNode, IsAt, IsAtCell, IsFor, IsSet as IsSet_, at
};
ghost { from Rattle.recipes.specs.Data use AddsStep };
ghost { from Rattle.recipes.specs.Graphs use call_of };
ghost { from Rattle.recipes.specs.Loops use Reaches, Repeats };
ghost { from Rattle.recipes.specs.Order use AreAmong, LookBack, uses_of };
ghost {
  from Rattle.recipes.specs.Plans use
    AreHeld, AreNeeded, HoldsNode, IsFree, IsHeld, IsMarked, IsPlan, Marks, MayPlace, MaySpread,
    Places, Planned, cell_operand, limit_of, unplanned, with_result
};
ghost { from Rattle.recipes.types use data-Datum as Datum, graph-Value as Value };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Results use OnOk };
ghost { from RattleTables.Table use IsIn };
ghost { from native.List use set };

use crate::Error;
use crate::allocate::{allocate, find_last_uses};
use crate::data::{Data, Datum, Operand};
use crate::few::fill;
use crate::format::REGISTERS;
use crate::graph::Value;
use crate::nodes::{Node, Nodes};
use limits::MAX_OFFSET;
use std::marker::Model;

/// What a cell holds before any step writes it.
const EMPTY: Value = Value::Scalar(0);

/// The first cells are the registers, and the rest are the slots from `first` on.
#[derive(Drop)]
pub struct Plan {
    first: usize,
    /// What each cell holds after the steps so far.
    holders: Vec<Value>,
    steps: Data,
    ghost invariant: {
        first ≤ MAX_OFFSET × length holders ≤ MAX_OFFSET
    },
}

impl Model for Plan {
    ghost Value = { Planned };

    ghost Plan = {
        λ first holders steps. record { first = first; holders = holders; steps = steps }
    };
}

/// Buffers for making a plan.
#[derive(Drop)]
pub struct Work {
    needed: Vec<bool>,
    last_uses: Vec<usize>,
    /// Where each node's result goes.
    cells: Vec<usize>,
    inputs: Vec<Operand>,
}

impl Work {
    pub fn new() -> Work {
        Work {
            needed: Vec::new(),
            last_uses: Vec::new(),
            cells: Vec::new(),
            inputs: Vec::new(),
        }
    }

    pub fn cells(&self) -> &[usize]
        ensures { result.now ≡ self.now.cells }
    {
        &self.cells
    }
}

/// What the steps are written from.
#[derive(Clone, Copy)]
pub(crate) struct Chosen<'a> {
    nodes: &'a Nodes,
    needed: &'a [bool],
    last_uses: &'a [usize],
    cells: &'a [usize],
}

impl Plan {
    pub fn new() -> Plan {
        Plan {
            first: 0,
            holders: Vec::new(),
            steps: Data::new(),
        }
    }

    /// Replaces it by a plan for these roots, which tries to put `kept` in the first slots.
    pub fn make(
        &mut self,
        nodes: &Nodes,
        roots: &[Value],
        kept: &[Value],
        first: usize,
        work: &mut Work,
    ) -> Result<(), Error>
        requires ordered { LookBack nodes.now × AreAmong (length nodes.now) roots.now }
        requires kept { Each (λ index. IsIn (Value.Node index) roots.now) kept.now }
        ensures plan { OnOk result (IsPlan nodes.now roots.now first self.new) }
        ensures held { OnOk result (Each (IsAtCell self.new work.new.cells) roots.now) }
    {
        let Work {
            needed,
            last_uses,
            cells,
            inputs,
        } = work;
        find_needed(nodes, roots, needed);
        if needed.len() > MAX_OFFSET as usize || kept.len() > MAX_OFFSET as usize {
            return Err(Error::TooLarge);
        }
        find_last_uses(nodes, needed.as_slice(), roots, last_uses);
        let count = allocate(needed.as_slice(), last_uses.as_slice(), kept, cells);

        self.restart(first, count)?;
        let chosen = Chosen {
            nodes,
            needed: needed.as_slice(),
            last_uses: last_uses.as_slice(),
            cells: cells.as_slice(),
        };
        self.place_all(chosen, inputs)
    }

    fn restart(&mut self, first: usize, count: usize) -> Result<(), Error>
        ensures { OnOk result (self.new ≡ unplanned first count) }
    {
        if first > MAX_OFFSET as usize || count > MAX_OFFSET as usize {
            return Err(Error::TooLarge);
        }

        self.first = first;
        fill(&mut self.holders, EMPTY, count);
        self.steps.clear();
        Ok(())
    }

    pub fn steps(&self) -> &[Datum]
        ensures { result.now ≡ self.now.steps }
    {
        self.steps.as_slice()
    }

    /// The word after its last slot.
    pub fn limit(&self) -> usize
        ensures { result ≡ limit_of self.now }
    {
        self.first + self.holders.len().saturating_sub(REGISTERS)
    }

    /// Replaces `out` by where these are held.
    #[inline(always)]
    pub fn operands(&self, cells: &[usize], values: &[Value], out: &mut Vec<Operand>)
        requires { Each (IsAtCell self.now cells.now) values.now }
        ensures { AreHeld self.now values.now out.new }
    {
        out.clear();
        for item in values {
            out.push(self.operand(cells, *item));
        }
    }

    #[inline(always)]
    pub fn operand(&self, cells: &[usize], value: Value) -> Operand
        requires { IfNode (IsAtCell self.now cells.now) value }
        ensures { IsHeld self.now value result }
    {
        match value {
            Value::Argument(index) => Operand::Argument(index),
            Value::Scalar(index) => Operand::Scalar(index),
            Value::Plain(id) => Operand::Plain(id),
            Value::Node(index) => self.result_of(cells, index),
        }
    }

    #[inline(always)]
    fn result_of(&self, cells: &[usize], index: usize) -> Operand
        requires { IsAtCell self.now cells.now index }
        ensures { HoldsNode self.now index result }
    {
        self.operand_for(cells[index])
    }

    fn operand_for(&self, cell: usize) -> Operand
        requires { cell < length self.now.holders }
        ensures { result ≡ cell_operand self.now.first cell }
    {
        if cell < REGISTERS {
            Operand::Register(cell)
        } else {
            Operand::Slot(self.first + (cell - REGISTERS))
        }
    }

    fn place_all(&mut self, chosen: Chosen<'_>, inputs: &mut Vec<Operand>) -> Result<(), Error>
        requires cells { IsFor chosen (length self.old.holders) }
        requires step { IsAt chosen 0 self.old }
        ensures places {
            OnOk result
              (Reaches (MayPlace chosen.nodes.now chosen.needed.now) self.old self.new)
        }
        ensures step { OnOk result (IsAt chosen (length chosen.needed.now) self.new) }
    {
        for item in 0..chosen.needed.len() {
            self.place_if_needed(chosen, item, inputs)?;
        }
        Ok(())
    }

    fn place_if_needed(
        &mut self,
        chosen: Chosen<'_>,
        index: usize,
        inputs: &mut Vec<Operand>,
    ) -> Result<(), Error>
        requires cells { IsFor chosen (length self.old.holders) × index < length chosen.needed.now }
        requires step { IsAt chosen index self.old }
        ensures places {
            OnOk result (MayPlace chosen.nodes.now chosen.needed.now self.old self.new)
        }
        ensures step {
            OnOk result (
              (length self.new.holders ≡ length self.old.holders)
              × IsAt chosen (index + 1) self.new)
        }
    {
        match needed_node(chosen.nodes, chosen.needed, index) {
            Some(node) => self.place(node, index, chosen.cells, inputs),
            None => Ok(()),
        }
    }

    fn place(
        &mut self,
        node: Node<'_>,
        index: usize,
        cells: &[usize],
        inputs: &mut Vec<Operand>,
    ) -> Result<(), Error>
        requires uses { Each (IsAtCell self.old cells.now) (uses_of (call_of node)) }
        requires cell {
            index < length cells.now
            × at cells.now index < length self.old.holders
            × IsFree self.old.holders (at cells.now index)
        }
        ensures places { OnOk result (Places (call_of node) index self.old self.new) }
        ensures holders {
            OnOk result
              (self.new.holders ≡ set self.old.holders (at cells.now index) (Value.Node index))
        }
    {
        let subject = self.operand(cells, node.subject);
        self.operands(cells, node.inputs, inputs);
        let cell = cells[index];
        let destination = self.operand_for(cell);

        self.push_step(node, destination, subject, inputs.as_slice())?;
        self.set_holder(cell, index);
        Ok(())
    }

    fn push_step(
        &mut self,
        node: Node<'_>,
        destination: Operand,
        subject: Operand,
        inputs: &[Operand],
    ) -> Result<(), Error>
        ensures first { self.new.first ≡ self.old.first }
        ensures holders { self.new.holders ≡ self.old.holders }
        ensures adds {
            OnOk result (
              AddsStep self.old.steps node.operation
                (Datum.Operand destination)
                subject inputs.now node.path.now self.new.steps)
        }
    {
        self.steps.push_step(
            node.operation,
            Datum::Operand(destination),
            subject,
            inputs,
            node.path,
        )
    }

    fn set_holder(&mut self, cell: usize, index: usize)
        requires { cell < length self.old.holders }
        ensures { self.new ≡ with_result self.old cell index }
    {
        self.holders[cell] = Value::Node(index);
    }
}

#[inline(always)]
pub fn needed_node<'a>(nodes: &'a Nodes, needed: &[bool], index: usize) -> Option<Node<'a>>
    requires { index < length needed.now × length needed.now ≤ length nodes.now }
    ensures found { IfSome result λ it. IsMarked nodes.now needed.now index (call_of it) }
    ensures missing { result ≡ None → ¬ IsSet_ needed.now index }
{
    if needed[index] {
        return Some(nodes.get(index));
    }
    None
}

/// It says nothing of the nodes after the last root.
fn find_needed(nodes: &Nodes, roots: &[Value], marks: &mut Vec<bool>)
    requires { LookBack nodes.now × AreAmong (length nodes.now) roots.now }
    ensures only { AreNeeded nodes.now roots.now marks.new }
    ensures size { length marks.new ≤ length nodes.now }
    ensures all { Each (IsSet_ marks.new) roots.now × AreClosed nodes.now marks.new 0 }
{
    let count = end_of(roots, nodes.len());
    fill(marks, false, count);
    mark_all(marks, roots);
    spread(marks, nodes, count);
}

fn end_of(roots: &[Value], limit: usize) -> usize
    requires { Each (λ index. index < limit) roots.now }
    ensures { result ≤ limit × Each (λ index. index < result) roots.now }
{
    let mut end = 0;
    for root in roots {
        end = end_with(end, *root, limit);
    }
    end
}

#[inline(always)]
fn end_with(end: usize, root: Value, limit: usize) -> usize
    requires { end ≤ limit × IfNode (λ index. index < limit) root }
    ensures { end ≤ result × result ≤ limit × IfNode (λ index. index < result) root }
{
    match root {
        Value::Node(index) => end.max(index + 1),
        _ => end,
    }
}

/// A node uses only earlier ones, so one pass from the last is enough.
fn spread(marks: &mut Vec<bool>, nodes: &Nodes, count: usize)
    requires { LookBack nodes.now × (length marks.old ≡ count) × count ≤ length nodes.now }
    ensures only { Reaches (MaySpread nodes.now) marks.old marks.new }
    ensures all { AreClosed nodes.now marks.new 0 }
{
    for item in 0..count {
        mark_inputs(marks, nodes, count - 1 - item);
    }
}

fn mark_inputs(marks: &mut Vec<bool>, nodes: &Nodes, index: usize)
    requires inside {
        LookBack nodes.now
        × index < length marks.old
        × length marks.old ≤ length nodes.now
    }
    requires later { AreClosed nodes.now marks.old (index + 1) }
    ensures only { MaySpread nodes.now marks.old marks.new }
    ensures all { AreClosed nodes.now marks.new index }
{
    if let Some(node) = needed_node(nodes, marks.as_slice(), index) {
        mark(marks, node.subject);
        mark_all(marks, node.inputs);
    }
}

#[inline(always)]
fn mark_all(marks: &mut Vec<bool>, values: &[Value])
    requires { Each (λ index. index < length marks.old) values.now }
    ensures only { Repeats Marks marks.old values.now marks.new }
    ensures all { Each (IsSet_ marks.new) values.now }
{
    for item in values {
        mark(marks, *item);
    }
}

#[inline(always)]
fn mark(marks: &mut Vec<bool>, value: Value)
    requires { IfNode (λ index. index < length marks.old) value }
    ensures only { Marks marks.old value marks.new }
    ensures all { IfNode (IsSet_ marks.new) value }
{
    if let Value::Node(index) = value {
        marks[index] = true;
    }
}
