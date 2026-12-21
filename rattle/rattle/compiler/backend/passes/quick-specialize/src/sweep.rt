// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Drops what the builder wrote but nothing needs, and keeps the rest in the store.

ghost {
  from Rattle.specializer.specs.Internal.Compacting use
    ListsVariables, SameTables, Sweeps, WritesCode
};
ghost { from Rattle.specializer.specs.Internal.Sweeping use CanChoose };
ghost { from Rattle.specializer.specs.Internal.Terms.Table use IsInside };

pub(crate) mod compact;
pub(crate) mod mark;
pub(crate) mod tails;

use crate::builder::{Builder, Variable};
use crate::code::Code;
use crate::table::{Span, Table};
use compact::{Numbers, compact};
use mark::{Plan, choose};
use tails::Tails;

#[derive(Drop)]
pub struct Marks {
    plan: Plan,
    numbers: Numbers,
    pub tails: Tails,
}

impl Marks {
    #[never_panics]
    pub fn new() -> Self {
        Marks {
            plan: Plan::new(),
            numbers: Numbers {
                instructions: Table::new(),
                variables: Table::new(),
            },
            tails: Tails::new(),
        }
    }
}

#[never_panics]
pub(crate) fn keep<level l>(
    b: &mut Builder<'_>,
    marks: &mut Marks,
    parameter_count: u32,
    returned: u32,
) -> Code
where
    l >= 1,
    logic l
    requires { CanChoose b.old.out b.old.store.lists parameter_count (length b.old.variables) }
    ensures swept { Sweeps b.old b.new parameter_count returned result }
    ensures written { WritesCode b.old b.new result }
    ensures header { (result.parameter_count ≡ parameter_count) × (result.result ≡ returned) }
    ensures inside {
        IsInside result.instructions b.new.store.instructions
        × IsInside result.variables b.new.store.lists
        × (length b.old.store.lists ≤ length b.new.store.lists)
    }
    ensures builder { b.new ≡ record b.old { store = b.new.store } }
    ensures tables { SameTables b.old.store b.new.store }
    ensures short {
        (length b.new.store.lists < 2 ^ 32) × (length b.new.store.instructions < 2 ^ 32)
    }
{
    let (source, count) = (&b.out, b.variables.len());
    choose(
        source,
        &b.store.lists,
        parameter_count,
        count,
        &mut marks.plan,
    );

    let variables = compact_variables(
        &b.variables,
        &marks.plan.is_read,
        &mut marks.numbers.variables,
        &mut b.store.lists,
    );
    let code = compact(source, &marks.plan, &mut marks.numbers, &mut b.store);
    Code {
        variables,
        parameter_count,
        result: returned,
        size: code.size.saturating_sub(parameter_count),
        ..code
    }
}

#[never_panics]
fn compact_variables(
    variables: &Table<Variable>,
    is_read: &Table<bool>,
    numbers: &mut Table<u32>,
    lists: &mut Table<u32>,
) -> Span
    requires { length variables.now ≤ length is_read.now }
    ensures listed {
        ListsVariables variables.now is_read.now lists.old lists.new numbers.new
          (length variables.now)
    }
    ensures start { result.start ≡ length lists.old }
    ensures end { result.start + result.len ≡ length lists.new }
    ensures short { length lists.new < 2 ^ 32 }
{
    let start = lists.len();
    numbers.clear();
    for index in 0..variables.len() {
        numbers.push(lists.len() - start);
        if is_read.item(index) {
            lists.push(variables.item(index).ty);
        }
    }
    let len = lists.len() - start;
    Span { start, len }
}
