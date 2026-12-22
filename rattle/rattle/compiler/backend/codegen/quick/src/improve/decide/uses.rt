// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where values, variables and labels are used.

ghost {
  from Rattle.flat.specs.Deciding use
    Covers, HasNoted, HasTables, IsLowered, IsRaised, Widens, is_read_from, is_read_outside
};
ghost { from Rattle.flat.specs.Internal.Existing use HasNamed, IsIndexed };
ghost { from Rattle.flat.types use builder-Builder as Builder };
ghost { from Rattle.flat_ir.specs.Program use third };
ghost { from native.List use get_or };

use crate::builder::Builder;
use crate::table::Table;
use flat_ir::*;

/// Bounds on the positions. They stay true when an operation is removed.
#[derive(Drop)]
pub struct Uses {
    last_reads: Table<u32>,
    first_gets: Table<u32>,
    last_gets: Table<u32>,
    first_jumps: Table<u32>,
}

impl Uses {
    pub fn new() -> Uses {
        Uses {
            last_reads: Table::new(),
            first_gets: Table::new(),
            last_gets: Table::new(),
            first_jumps: Table::new(),
        }
    }

    pub fn find(&mut self, b: &Builder)
        requires { IsIndexed b.now }
        ensures { Covers self.new b.now }
    {
        self.last_reads.fill(b.ops.len(), 0);
        self.first_gets.fill(b.variables.len(), NONE);
        self.last_gets.fill(b.variables.len(), 0);
        self.first_jumps.fill(b.targets.len(), NONE);
        for position in 0..b.ops.len() {
            self.note(b.at(position), position);
        }
    }

    #[inline(always)]
    pub fn note(&mut self, op: Op, position: u32)
        requires { (b : Builder) × HasTables self.old b × HasNamed b op }
        ensures notes { HasNoted self.new op position }
        ensures widens { Widens self.old self.new }
    {
        raise(&mut self.last_reads, op.a, position);
        raise(&mut self.last_reads, op.b, position);
        raise(&mut self.last_reads, third(op), position);
        match op.kind {
            Kind::Get => {
                lower(&mut self.first_gets, op.c, position);
                raise(&mut self.last_gets, op.c, position);
            }
            Kind::Jump | Kind::Branch => lower(&mut self.first_jumps, op.c, position),
            _ => {}
        }
    }

    /// Whether something from `end` on may read the value.
    #[inline(always)]
    pub fn is_read_from(&self, value: Value, end: u32) -> bool
        requires { value < length self.now.last_reads }
        ensures { result ≡ is_read_from self.now end value }
    {
        self.last_reads.item(value) >= end
    }

    /// Whether something outside the positions may read the variable.
    #[inline(always)]
    pub fn is_read_outside(&self, variable: Variable, start: u32, end: u32) -> bool
        requires {
            (variable < length self.now.first_gets) × (variable < length self.now.last_gets)
        }
        ensures { result ≡ is_read_outside self.now start end variable }
    {
        self.first_gets.item(variable) < start || self.last_gets.item(variable) >= end
    }

    /// Whether a jump before `start` may go to the label.
    #[inline(always)]
    pub fn is_aimed_before(&self, label: Label, start: u32) -> bool
        requires { label < length self.now.first_jumps }
        ensures { result ≡ ltb (get_or self.now.first_jumps label 0) start }
    {
        self.first_jumps.item(label) < start
    }
}

#[inline(always)]
pub fn third(op: Op) -> Value
    ensures { result ≡ third op }
{
    if has_third(op.kind) { op.c } else { ANY }
}

#[inline(always)]
fn raise(table: &mut Table<u32>, index: u32, position: u32)
    requires { index < length table.old }
    ensures raises { IsRaised table.old table.new }
    ensures here { position ≤ get_or table.new index 0 }
{
    table.put(index, table.item(index).max(position));
}

#[inline(always)]
fn lower(table: &mut Table<u32>, index: u32, position: u32)
    requires { index < length table.old }
    ensures lowers { IsLowered table.old table.new }
    ensures here { get_or table.new index 0 ≤ position }
{
    table.put(index, table.item(index).min(position));
}
