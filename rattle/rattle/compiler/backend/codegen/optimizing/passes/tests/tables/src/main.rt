// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A switch in a loop that only picks numbers becomes a load.

use ids::{At, Case, Class, Label, Run};
use machine::{Size, Width};
use mid::{BinOp, Block, Cond, Inst, Operand, Otherwise, Reg, Term, Test};
use o3_graph::{Callee, EMPTY, Graph, Target, between};
use o3_passes::{Options, Tables, run};
use wide_x64_low::Func;

const LEFT: Reg = Reg { id: 0 };

const SUM: Reg = Reg { id: 1 };

const KEY: Reg = Reg { id: 2 };

const PICKED: Reg = Reg { id: 3 };

const END: usize = 3;

const DEFAULT: usize = 4;

fn main() {
    let mut all = o3_worker::zeroed::tables().expect("room for the tables");
    let tables = &mut all.passes;
    let dense = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
    let pool = pool_of(&sums(&dense, 0xFFFF), tables);
    expect("a table has a row for each key", pool == Some(6));
    expect("no jump table is left", jumps(tables.back.allocated) == 0);

    let pool = pool_of(&sums(&[1, 3, 7, 12], 15), tables);
    expect("a small key has a row for each value", pool == Some(8));
    expect("only the loop tests", branches(tables.back.allocated) <= 2);

    let signed = [
        0xFFFA, 0xFFFB, 0xFFFC, 0xFFFD, 0xFFFE, 0xFFFF, 0, 1, 2, 3, 4, 5,
    ];
    let pool = pool_of(&sums(&signed, 0xFFFF), tables);
    expect("keys on both sides of 0 share a table", pool == Some(6));

    let mut gaps = sums(&[0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22], 0xFFFF);
    gaps.blocks[DEFAULT].term = gaps.blocks[END].term;
    let pool = pool_of(&gaps, tables);
    expect("gaps that leave the loop are masked", pool == Some(12));
    expect(
        "and no jump table is left",
        jumps(tables.back.allocated) == 0,
    );
}

/// Mixes into a sum the number that the low bits of the argument pick, until no bit is left.
fn sums(keys: &[u64], mask: u64) -> Graph {
    let mut graph = Graph::new();
    graph.classes = vec![Class::Int; 4];
    graph.results.push(LEFT);
    graph.operands.push(register(SUM));
    graph.parameters = between(0, 1);
    graph.locations = vec![At::Gpr { n: 7 }, At::Gpr { n: 0 }];
    add_callee(&mut graph, between(0, 1), between(1, 2));
    add_callee(&mut graph, EMPTY, EMPTY);

    let (head, join, end, rest, arms) = (1, 2, END as u32, DEFAULT as u32, 5);
    for arm in 0..keys.len() {
        let to = Label {
            id: arms + arm as u32,
        };
        graph.cases.push(Case { key: keys[arm], to });
    }
    let switch = Term::Switch {
        on: KEY,
        cases: between(0, keys.len()),
        otherwise: Otherwise::Goto {
            to: Label { id: rest },
        },
    };
    let again = Term::Branch {
        test: Test::Int {
            cond: Cond::Ne,
            w: Width::W64,
            lhs: register(LEFT),
            rhs: number(0),
        },
        yes: Label { id: head },
        no: Label { id: end },
    };
    let mixes = [
        binary(BinOp::Xor, SUM, SUM, register(PICKED)),
        binary(BinOp::Shr, LEFT, LEFT, number(1)),
    ];
    let values = between(0, 1);
    add_block(&mut graph, &[pick(SUM, 0)], jump(head));
    add_block(
        &mut graph,
        &[binary(BinOp::And, KEY, LEFT, number(mask))],
        switch,
    );
    add_block(&mut graph, &mixes, again);
    add_block(&mut graph, &[], Term::Return { values });
    add_block(&mut graph, &[pick(PICKED, 5)], jump(join));
    for &key in keys {
        let picked = 0x1_0000 + key * key % 7919;
        add_block(&mut graph, &[pick(PICKED, picked)], jump(join));
    }
    graph
}

fn pick(dst: Reg, bits: u64) -> Inst {
    let src = number(bits);
    Inst::Move { dst, src }
}

fn binary(op: BinOp, dst: Reg, lhs: Reg, rhs: Operand) -> Inst {
    let (s, lhs) = (Size::S64, register(lhs));
    Inst::Bin {
        op,
        s,
        dst,
        lhs,
        rhs,
    }
}

fn add_callee(graph: &mut Graph, parameters: Run, results: Run) {
    graph.callees.push(Callee {
        target: Target::Code,
        parameters,
        results,
        leaves: false,
    });
}

fn add_block(graph: &mut Graph, lines: &[Inst], term: Term) {
    let start = graph.instructions.len();
    graph.instructions.extend_from_slice(lines);
    let insts = between(start, graph.instructions.len());
    graph.blocks.push(Block { insts, term });
}

fn jump(id: u32) -> Term {
    Term::Jump { to: Label { id } }
}

fn register(reg: Reg) -> Operand {
    Operand::Reg { reg }
}

fn number(bits: u64) -> Operand {
    Operand::Imm { bits }
}

/// How many words the pool has.
fn pool_of(graph: &Graph, tables: &mut Tables) -> Option<usize> {
    let pool = run(graph, Options::usual(), tables).ok()?;
    Some(pool.len())
}

fn jumps(f: &Func) -> usize {
    let mut count = 0;
    for block in &f.blocks[..f.nblocks] {
        count += matches!(block.term, wide_low::Term::Table { .. }) as usize;
    }
    count
}

fn branches(f: &Func) -> usize {
    let mut count = 0;
    for block in &f.blocks[..f.nblocks] {
        count += matches!(block.term, wide_low::Term::Jcc { .. }) as usize;
    }
    count
}

fn expect(claim: &str, holds: bool) {
    assert!(holds, "{}", claim);
    println!("ok: {}", claim);
}
