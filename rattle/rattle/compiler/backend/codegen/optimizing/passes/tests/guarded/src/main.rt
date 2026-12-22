// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A greatest or least value that takes only the odd items is found on lanes.

use ids::{At, Class, Label};
use machine::{Scale, Size, Width};
use mid::{Addr, Base, BinOp, Block, Cond, Index, Inst, Operand, Reg, Term, Test};
use o3_graph::{Callee, EMPTY, Graph, Target, between};
use o3_passes::{Options, Tables, run};

const ITEMS: Reg = Reg { id: 0 };

const OUT: Reg = Reg { id: 1 };

const END: Reg = Reg { id: 2 };

const COUNT: Reg = Reg { id: 3 };

const BEST: Reg = Reg { id: 4 };

fn reg(reg: Reg) -> Operand {
    Operand::Reg { reg }
}

fn number(bits: u64) -> Operand {
    Operand::Imm { bits }
}

fn fresh(graph: &mut Graph) -> Reg {
    let id = graph.classes.len() as u32;
    graph.classes.push(Class::Int);
    Reg { id }
}

fn line(graph: &mut Graph, op: BinOp, s: Size, lhs: Reg, rhs: Operand) -> Reg {
    let (dst, lhs) = (fresh(graph), reg(lhs));
    graph.instructions.push(Inst::Bin {
        op,
        s,
        dst,
        lhs,
        rhs,
    });
    dst
}

/// Keeps each odd item that stands in this order to the one kept, which starts as `first`.
fn keeps(order: Cond, first: Operand) -> Graph {
    let mut graph = Graph::new();
    graph.classes = vec![Class::Int; 5];
    graph.results = vec![ITEMS, OUT, END];
    graph.parameters = between(0, 3);
    graph.locations = [7, 6, 2].iter().map(|&n| At::Gpr { n }).collect();
    graph.callees.push(Callee {
        target: Target::Code,
        parameters: between(0, 3),
        results: EMPTY,
        leaves: false,
    });
    for (dst, src) in [(COUNT, number(0)), (BEST, first)] {
        graph.instructions.push(Inst::Move { dst, src });
    }
    let (w, scale) = (Width::W32, Scale::X4);
    let addr = Addr {
        base: Base::Reg { reg: ITEMS },
        index: Index::Scaled { reg: COUNT, scale },
        disp: 0,
    };
    let item = fresh(&mut graph);
    graph.instructions.push(Inst::Load { w, dst: item, addr });
    let odd = line(&mut graph, BinOp::And, Size::S32, item, number(1));
    let better = fresh(&mut graph);
    let choices = [
        (order, reg(item), reg(BEST), better, reg(item)),
        (Cond::Ne, reg(odd), number(0), BEST, reg(better)),
    ];
    for (cond, lhs, rhs, dst, yes) in choices {
        let (test, no) = (Test::Int { cond, w, lhs, rhs }, reg(BEST));
        graph.instructions.push(Inst::Select { test, dst, yes, no });
    }
    graph.instructions.push(Inst::Bin {
        op: BinOp::Add,
        s: Size::S64,
        dst: COUNT,
        lhs: reg(COUNT),
        rhs: number(1),
    });
    let test = Test::Int {
        cond: Cond::Ult,
        w: Width::W64,
        lhs: reg(COUNT),
        rhs: reg(END),
    };
    let (yes, no) = (Label { id: 1 }, Label { id: 2 });
    let rows = graph.instructions.len();
    let addr = Addr {
        base: Base::Reg { reg: OUT },
        index: Index::None,
        disp: 0,
    };
    let (w, src) = (Width::W64, reg(BEST));
    graph.instructions.push(Inst::Store { w, addr, src });
    for (insts, term) in [
        (between(0, 2), Term::Jump { to: yes }),
        (between(2, rows), Term::Branch { test, yes, no }),
        (between(rows, rows + 1), Term::Return { values: EMPTY }),
    ] {
        graph.blocks.push(Block { insts, term });
    }
    graph
}

/// Whether the loop is wide.
fn show(name: &str, graph: &Graph, tables: &mut Tables) {
    let is_ok = run(graph, Options::usual(), tables).is_ok();
    let f = &tables.middle.spare;
    let rows = &f.insts[..f.ninsts];
    let wide = rows.iter().any(|inst| matches!(inst, Inst::Lanes { .. }));
    println!("{}: {}, wide {}", name, is_ok, wide);
}

fn main() {
    let mut all = o3_worker::zeroed::tables().expect("room for the tables");
    let t = &mut all.passes;
    show("the greatest", &keeps(Cond::Ugt, number(0)), t);
    show(
        "the least, signed",
        &keeps(Cond::Sle, number(0x7fff_ffff)),
        t,
    );
    show("from a wider word", &keeps(Cond::Uge, reg(OUT)), t);
    show("one that differs", &keeps(Cond::Ne, number(0)), t);
}
