// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A loop stays wide where the code after it reads the value that each turn hands to the next.

use ids::{At, Class, Label};
use machine::{Scale, Size, Width};
use mid::{Addr, Base, BinOp, Block, Cond, Index, Inst, Operand, Reg, Term, Test};
use o3_graph::{Callee, EMPTY, Graph, Target, between};
use o3_passes::{Options, Tables, run};

const ITEMS: Reg = Reg { id: 0 };

const OUT: Reg = Reg { id: 1 };

const END: Reg = Reg { id: 2 };

const COUNT: Reg = Reg { id: 3 };

const BEFORE: Reg = Reg { id: 4 };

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

/// Replaces each item by its distance from the one before. Then it stores the last item, or
/// without `is_handed` the last distance.
fn distances(is_handed: bool) -> Graph {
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
    for dst in [COUNT, BEFORE] {
        let src = number(0);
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
    let distance = line(&mut graph, BinOp::Sub, Size::S32, item, reg(BEFORE));
    let src = reg(distance);
    graph.instructions.push(Inst::Store { w, addr, src });
    let (dst, src) = (BEFORE, reg(item));
    graph.instructions.push(Inst::Move { dst, src });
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
    let src = reg(if is_handed { item } else { distance });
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
    show("the value handed on", &distances(true), &mut all.passes);
    show("another value", &distances(false), &mut all.passes);
}
