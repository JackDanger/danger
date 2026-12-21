// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Functions that the passes have to accept and improve.

mod graphs;

use mid::Cond;
use o3_graph::Graph;
use o3_passes::{Options, Tables, run};
use wide_low::{Inst, Loc, Term};
use wide_x64_low::Func;
use x64::{Op, R11};

fn main() {
    let mut all = o3_worker::zeroed::tables().expect("room for the tables");
    let tables = &mut all.passes;
    for shares_tails in [false, true] {
        let options = Options {
            shares_tails,
            ..Options::usual()
        };
        improves(options, tables);
        keeps_result_addresses(options, tables);
    }
}

fn improves(options: Options, tables: &mut Tables) {
    let pool = pool_of(&graphs::counts(Cond::Ult, 1), options, tables);
    expect("a loop that only counts goes", pool == Some(vec![]));
    expect("no branch is left", branches(tables.back.allocated) == 0);

    let pool = pool_of(&graphs::counts(Cond::Ne, 2), options, tables);
    expect("a loop that may not end compiles", pool.is_some());
    expect("and it stays", branches(tables.back.allocated) > 0);

    let pool = pool_of(&graphs::spins(), options, tables);
    expect("an endless loop compiles", pool.is_some());
    expect("and never returns", returns(tables.back.allocated) == 0);

    let pool = pool_of(&graphs::adds_float(graphs::HALF), options, tables);
    expect("a float is pooled", pool == Some(vec![graphs::HALF]));
    expect("and is loaded", addresses(tables.back.allocated) == 1);

    let pool = pool_of(&graphs::scales_in_steps(), options, tables);
    expect("three blocks load floats", pool.is_some());
    expect("from one address", addresses(tables.back.allocated) == 1);

    let pool = pool_of(&graphs::passes_a_field(), options, tables);
    expect("a field's address is passed twice", pool.is_some());
    expect("and computed twice", sums(tables.back.allocated) == 2);
}

fn keeps_result_addresses(options: Options, tables: &mut Tables) {
    let pool = pool_of(&graphs::calls(false), options, tables);
    let is_set = moves_to_r11(tables.back.allocated);
    expect("r11 stays", pool.is_some() && is_set);

    let pool = pool_of(&graphs::calls(true), options, tables);
    let is_set = moves_to_r11(tables.back.allocated);
    expect("also after a descriptor", pool.is_some() && is_set);
}

fn pool_of(graph: &Graph, options: Options, tables: &mut Tables) -> Option<Vec<u64>> {
    run(graph, options, tables).ok()
}

fn branches(f: &Func) -> usize {
    let mut count = 0;
    for block in &f.blocks[..f.nblocks] {
        count += matches!(block.term, Term::Jcc { .. }) as usize;
    }
    count
}

fn returns(f: &Func) -> usize {
    let mut count = 0;
    for block in &f.blocks[..f.nblocks] {
        count += matches!(block.term, Term::Ret) as usize;
    }
    count
}

fn addresses(f: &Func) -> usize {
    let mut count = 0;
    for line in &f.insts[..f.ninsts] {
        count += matches!(line, Inst::Address { at: 0, .. }) as usize;
    }
    count
}

fn moves_to_r11(f: &Func) -> bool {
    let moves = |line: &Inst<
        Op,
    >| matches!(line, Inst::Move { dst: Loc::Gpr { reg }, .. } if reg.n == R11.n);
    f.insts[..f.ninsts].iter().any(moves)
}

fn sums(f: &Func) -> usize {
    let mut count = 0;
    for line in &f.insts[..f.ninsts] {
        count += matches!(line, Inst::Op { op: Op::Lea { .. } }) as usize;
    }
    count
}

fn expect(claim: &str, holds: bool) {
    assert!(holds, "{}", claim);
    println!("ok: {}", claim);
}
