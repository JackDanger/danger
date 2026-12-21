// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A checked product ends on the overflow flag, and a product of two extended words is one line.

use ids::{At, Class, Label};
use machine::{Size, Width};
use mid::{Addr, Base, BinOp, Block, Cond, Index, Inst, Operand, Reg, Term, Test};
use o3_graph::{Callee, EMPTY, Graph, Target, between};
use o3_passes::{Options, Tables, run};
use wide_x64_low::Term as End;
use x64::Op;

const PLACE: Operand = Operand::Reg { reg: Reg { id: 0 } };

const LEFT: Operand = Operand::Reg { reg: Reg { id: 1 } };

const RIGHT: Operand = Operand::Reg { reg: Reg { id: 2 } };

fn reg(id: u32) -> Operand {
    Operand::Reg { reg: Reg { id } }
}

fn number(bits: u64) -> Operand {
    Operand::Imm { bits }
}

fn start() -> Graph {
    let mut graph = Graph::new();
    graph.classes = vec![Class::Int; 3];
    graph.results = vec![Reg { id: 0 }, Reg { id: 1 }, Reg { id: 2 }];
    graph.parameters = between(0, 3);
    graph.locations = vec![At::Gpr { n: 7 }, At::Gpr { n: 6 }, At::Gpr { n: 2 }];
    graph.callees.push(Callee {
        target: Target::Code,
        parameters: between(0, 3),
        results: EMPTY,
        leaves: false,
    });
    graph
}

fn line(graph: &mut Graph, op: BinOp, lhs: Operand, rhs: Operand) -> Operand {
    let id = graph.classes.len() as u32;
    graph.classes.push(Class::Int);
    graph.instructions.push(Inst::Bin {
        op,
        s: Size::S64,
        dst: Reg { id },
        lhs,
        rhs,
    });
    reg(id)
}

fn store(graph: &mut Graph, disp: i32, src: Operand) {
    let Operand::Reg { reg } = PLACE else {
        return;
    };
    let addr = Addr {
        base: Base::Reg { reg },
        index: Index::None,
        disp,
    };
    let w = Width::W64;
    graph.instructions.push(Inst::Store { w, addr, src });
}

fn checked(by: u64) -> Graph {
    let mut graph = start();
    let low = line(&mut graph, BinOp::Mul, LEFT, number(by));
    let high = line(&mut graph, BinOp::MulHighSigned, LEFT, number(by));
    let sign = line(&mut graph, BinOp::Sar, low, number(63));
    store(&mut graph, 0, low);
    let term = Term::Branch {
        test: Test::Int {
            cond: Cond::Ne,
            w: Width::W64,
            lhs: high,
            rhs: sign,
        },
        yes: Label { id: 2 },
        no: Label { id: 1 },
    };
    let end = Term::Return { values: EMPTY };
    for (insts, term) in [(between(0, 3), term), (between(3, 4), end), (EMPTY, end)] {
        graph.blocks.push(Block { insts, term });
    }
    graph
}

fn extended() -> Graph {
    let mut graph = start();
    let left_sign = line(&mut graph, BinOp::Sar, LEFT, number(63));
    let right_sign = line(&mut graph, BinOp::Sar, RIGHT, number(63));
    let low = line(&mut graph, BinOp::Mul, LEFT, RIGHT);
    let carried = line(&mut graph, BinOp::MulHigh, LEFT, RIGHT);
    let first = line(&mut graph, BinOp::Mul, LEFT, right_sign);
    let second = line(&mut graph, BinOp::Mul, left_sign, RIGHT);
    let both = line(&mut graph, BinOp::Add, first, second);
    let high = line(&mut graph, BinOp::Add, carried, both);
    store(&mut graph, 0, low);
    store(&mut graph, 8, high);
    graph.blocks.push(Block {
        insts: between(0, 10),
        term: Term::Return { values: EMPTY },
    });
    graph
}

fn show(name: &str, graph: &Graph, tables: &mut Tables) {
    let is_ok = run(graph, Options::usual(), tables).is_ok();
    let f = &tables.back.allocated;
    let (mut products, mut shifts, mut by_flag) = (0, 0, false);
    for inst in &f.insts[..f.ninsts] {
        if let wide_low::Inst::Op { op } = inst {
            products += matches!(op, Op::Imul { .. } | Op::ImulImm { .. } | Op::Wide { .. }) as u32;
            shifts += matches!(op, Op::Shift { .. }) as u32;
        }
    }
    for block in &f.blocks[..f.nblocks] {
        if let End::Jcc { cond, .. } = block.term {
            by_flag |= matches!(cond, x64::Cond::O | x64::Cond::No);
        }
    }
    println!(
        "{}: {}, products {}, shifts {}, by the flag {}",
        name, is_ok, products, shifts, by_flag
    );
}

fn main() {
    let mut all = o3_worker::zeroed::tables().expect("room for the tables");
    let tables = &mut all.passes;
    show("by 0", &checked(0), tables);
    show("by 1", &checked(1), tables);
    show("by 2", &checked(2), tables);
    show("by 8", &checked(8), tables);
    show("by 1024", &checked(1024), tables);
    show("by -1", &checked(u64::MAX), tables);
    show("extended", &extended(), tables);
}
