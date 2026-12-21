// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Turns a switch that only picks numbers into loads from the function's constant pool.

ghost { from Rattle.columns.specs.Columning use PlanLong, RowsLong };
ghost { from Rattle.mid.specs.Graph use graph };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.o3_passes.specs.Internal use Extends, LoadsFrom };

use crate::tables::first;
use columns::search::{self, Rows};
use columns::{Plan, look_up_all};
use ids::Run;
use machine::Width;
use mid::{Block, Func, Otherwise, Term};
use simplify::edit::replace_with;

/// Finding a column in the pool takes linear time. A column that would pass this is left out.
const MOST_WORDS: usize = 4096;

/// Gives the pool with the new columns. A switch that has changed leaves new blocks.
pub fn look_up<level l>(function: &mut Func, spare: &mut Func, pool: Vec<u64>) -> Vec<u64>
where
    l >= 1,
    logic l
    requires { Sized function.old × Sized spare.old }
    ensures sized { Sized function.new × Sized spare.new }
    ensures extends { Extends pool result }
    ensures loads { LoadsFrom result (graph function.old) (graph function.new) }
{
    let words = propose(function, &pool);
    if words.is_empty() || words.len() > MOST_WORDS || !mid_func::shape::fits(function) {
        return pool;
    }

    replace_with(spare, function);
    look_up_all(spare, &words);
    if spare.nblocks <= function.nblocks {
        return pool;
    }
    replace_with(function, spare);
    words
}

fn propose(function: &Func, pool: &[u64]) -> Vec<u64>
    requires { Sized function.now }
    ensures { Extends pool.now result }
{
    let mut words = pool.to_vec();
    for block in first(&function.blocks, function.nblocks) {
        add_switch(&mut words, function, *block);
    }
    words
}

fn add_switch(words: &mut Vec<u64>, function: &Func, block: Block)
    requires { Sized function.now }
    ensures { Extends words.old words.new }
{
    let Term::Switch {
        cases,
        otherwise,
        ..
    } = block.term
    else {
        return;
    };
    if let Some(plan) = search::plan(function, block, cases) {
        add_columns(words, function, &plan, cases, otherwise);
    }
}

fn add_columns(words: &mut Vec<u64>, function: &Func, plan: &Plan, cases: Run, otherwise: Otherwise)
    requires { Sized function.now × PlanLong plan.now }
    ensures { Extends words.old words.new }
{
    for column in 0..plan.ncolumns {
        add_new_rows(
            words,
            &search::rows_of(function, plan, column, cases, otherwise),
        );
    }
}

/// Adds the rows, unless they lie there already or have no room.
fn add_new_rows(words: &mut Vec<u64>, rows: &Rows)
    requires { RowsLong rows.now }
    ensures { Extends words.old words.new }
{
    let room = MOST_WORDS - search::words_for(rows);
    if words.len() <= room && search::find(words, rows).is_none() {
        add_rows(words, rows);
    }
}

fn add_rows(words: &mut Vec<u64>, rows: &Rows)
    requires { RowsLong rows.now }
    ensures { Extends words.old words.new }
{
    let bits: u32 = match rows.w {
        Width::W8 => 8,
        Width::W16 => 16,
        Width::W32 => 32,
        Width::W64 => 64,
    };

    let (mut word, mut filled) = (0u64, 0u32);
    for row in first(&rows.bits, rows.len) {
        // No case reads a row that has no number.
        word |= row.unwrap_or(0) << filled;
        filled = (filled + bits) % 64;
        if filled == 0 {
            words.push(word);
            word = 0;
        }
    }
    if filled > 0 {
        words.push(word);
    }
}
