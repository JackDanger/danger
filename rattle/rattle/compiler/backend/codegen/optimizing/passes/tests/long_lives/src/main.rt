// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A function whose long lives outgrow the table of liveness is simplified all the same, and so is
//! one long block with many more values than registers.

use ids::{At, Class, Label};
use machine::{Size, Width};
use mid::{Addr, Base, BinOp, Block, Cond, Index, Inst, Operand, Reg, Term, Test};
use o3_graph::{Callee, EMPTY, Graph, Target, between};
use o3_passes::{Options, Tables, run};

const FROM: Reg = Reg { id: 0 };

const VALUES: u32 = 3000;

/// With the value that a block reads, these fill a word of the table.
const PASSED: u32 = 63;

fn reg(id: u32) -> Operand {
    Operand::Reg { reg: Reg { id } }
}

fn word(nth: u32) -> Addr {
    Addr {
        base: Base::Reg { reg: FROM },
        index: Index::None,
        disp: 8 * nth as i32,
    }
}

/// Ends the block, which goes on to the next one unless the register holds 0.
fn end(graph: &mut Graph, first: usize, tested: u32) {
    let test = Test::Int {
        cond: Cond::Eq,
        w: Width::W64,
        lhs: reg(tested),
        rhs: Operand::Imm { bits: 0 },
    };
    let next = graph.blocks.len() as u32 + 1;
    graph.blocks.push(Block {
        insts: between(first, graph.instructions.len()),
        term: Term::Branch {
            test,
            yes: Label { id: 2 * VALUES },
            no: Label { id: next },
        },
    });
}

/// Loads the values, a block each. Then each block mixes one into words that the last block made.
fn long_lives() -> Graph {
    let mut graph = Graph::new();
    graph.classes = vec![Class::Int; (1 + VALUES + VALUES * PASSED) as usize];
    graph.results = vec![FROM];
    graph.parameters = between(0, 1);
    graph.locations = vec![At::Gpr { n: 7 }];
    graph.callees.push(Callee {
        target: Target::Code,
        parameters: between(0, 1),
        results: EMPTY,
        leaves: false,
    });
    for nth in 0..VALUES {
        let first = graph.instructions.len();
        graph.instructions.push(Inst::Load {
            w: Width::W64,
            dst: Reg { id: 1 + nth },
            addr: word(nth),
        });
        end(&mut graph, first, 1 + nth);
    }
    for nth in 0..VALUES {
        let first = graph.instructions.len();
        let made = 1 + VALUES + nth * PASSED;
        for k in 0..PASSED {
            let last = if nth == 0 { 1 + k } else { made - PASSED + k };
            graph.instructions.push(Inst::Bin {
                op: BinOp::Add,
                s: Size::S64,
                dst: Reg { id: made + k },
                lhs: reg(last),
                rhs: reg(1 + nth),
            });
        }
        graph.instructions.push(Inst::Store {
            w: Width::W64,
            addr: word(nth),
            src: reg(made + nth % PASSED),
        });
        end(&mut graph, first, made);
    }
    graph.blocks.push(Block {
        insts: EMPTY,
        term: Term::Return { values: EMPTY },
    });
    graph
}

const WORDS: u32 = 64;

const ROUNDS: u32 = 62;

fn bin(graph: &mut Graph, op: BinOp, dst: u32, lhs: u32, rhs: Operand) {
    graph.instructions.push(Inst::Bin {
        op,
        s: Size::S64,
        dst: Reg { id: dst },
        lhs: reg(lhs),
        rhs,
    });
}

/// Each round rotates all the words, and then mixes each with two others.
fn crowded() -> Graph {
    let mut graph = Graph::new();
    let (words, turned, other) = (1, 1 + WORDS, 1 + 2 * WORDS);
    graph.classes = vec![Class::Int; other as usize + 1];
    graph.results = vec![FROM];
    graph.parameters = between(0, 1);
    graph.locations = vec![At::Gpr { n: 7 }];
    graph.callees.push(Callee {
        target: Target::Code,
        parameters: between(0, 1),
        results: EMPTY,
        leaves: false,
    });
    for nth in 0..WORDS {
        graph.instructions.push(Inst::Load {
            w: Width::W64,
            dst: Reg { id: words + nth },
            addr: word(nth),
        });
    }
    for round in 0..ROUNDS {
        for nth in 0..WORDS {
            let bits = ((nth + round) % 63 + 1) as u64;
            bin(
                &mut graph,
                BinOp::Rol,
                turned + nth,
                words + nth,
                Operand::Imm { bits },
            );
        }
        for nth in 0..WORDS {
            let (first, second) = ((5 * nth + 1) % WORDS, (3 * nth + 7) % WORDS);
            let bits = u64::MAX;
            bin(
                &mut graph,
                BinOp::Xor,
                other,
                turned + first,
                Operand::Imm { bits },
            );
            bin(&mut graph, BinOp::And, other, other, reg(turned + second));
            bin(
                &mut graph,
                BinOp::Xor,
                words + nth,
                turned + WORDS - 1 - nth,
                reg(other),
            );
        }
    }
    for nth in 0..WORDS {
        graph.instructions.push(Inst::Store {
            w: Width::W64,
            addr: word(nth),
            src: reg(words + nth),
        });
    }
    graph.blocks.push(Block {
        insts: between(0, graph.instructions.len()),
        term: Term::Return { values: EMPTY },
    });
    graph
}

fn main() {
    let mut all = o3_worker::zeroed::tables().expect("room for the tables");
    let tables: &mut Tables = &mut all.passes;
    let is_ok = run(&long_lives(), Options::usual(), tables).is_ok();
    let skipped = tables.skipped().count;
    println!("is compiled: {}, steps skipped: {}", is_ok, skipped);
    let is_ok = run(&crowded(), Options::usual(), tables).is_ok();
    let is_first = tables.refused_simplified().is_none();
    println!("is compiled: {}, at the first try: {}", is_ok, is_first);
}
