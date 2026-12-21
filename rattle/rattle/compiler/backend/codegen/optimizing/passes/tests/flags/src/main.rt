// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A test whether two flags are alike is made of their masks, in their own lanes.

use ids::{At, Class, Label};
use machine::{Scale, Size, Width};
use mid::{Addr, Base, BinOp, Block, Cond, Index, Inst, LaneOp, Operand, Reg, Term, Test};
use o3_graph::{Callee, EMPTY, Graph, Target, between};
use o3_passes::{Options, Tables, run};

const ITEMS: Reg = Reg { id: 0 };

const OTHER: Reg = Reg { id: 1 };

const END: Reg = Reg { id: 2 };

const COUNT: Reg = Reg { id: 3 };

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

fn is_below(graph: &mut Graph, lhs: Reg, rhs: Operand) -> Reg {
    let (dst, lhs) = (fresh(graph), reg(lhs));
    let (cond, w) = (Cond::Slt, Width::W32);
    let test = Test::Int { cond, w, lhs, rhs };
    graph.instructions.push(Inst::Set { dst, test });
    dst
}

/// Adds to each item, or stores 7 by a test of two flags.
fn picks(cond: Cond) -> Graph {
    let mut graph = Graph::new();
    graph.classes = vec![Class::Int; 4];
    graph.results = vec![ITEMS, OTHER, END];
    graph.parameters = between(0, 3);
    graph.locations = [7, 6, 2].iter().map(|&n| At::Gpr { n }).collect();
    graph.callees.push(Callee {
        target: Target::Code,
        parameters: between(0, 3),
        results: EMPTY,
        leaves: false,
    });
    let src = number(0);
    graph.instructions.push(Inst::Move { dst: COUNT, src });
    let (w, scale) = (Width::W32, Scale::X4);
    let addr = Addr {
        base: Base::Reg { reg: ITEMS },
        index: Index::Scaled { reg: COUNT, scale },
        disp: 0,
    };
    let item = fresh(&mut graph);
    graph.instructions.push(Inst::Load { w, dst: item, addr });
    let sum = line(&mut graph, BinOp::Add, Size::S32, item, reg(OTHER));
    let fell = is_below(&mut graph, sum, reg(item));
    let low = is_below(&mut graph, item, number(9));
    let dst = fresh(&mut graph);
    graph.instructions.push(Inst::Select {
        test: Test::Int {
            cond,
            w: Width::W8,
            lhs: reg(fell),
            rhs: reg(low),
        },
        dst,
        yes: reg(sum),
        no: number(7),
    });
    let src = reg(dst);
    graph.instructions.push(Inst::Store { w, addr, src });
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
    for (insts, term) in [
        (between(0, 1), Term::Jump { to: yes }),
        (between(1, rows), Term::Branch { test, yes, no }),
        (EMPTY, Term::Return { values: EMPTY }),
    ] {
        graph.blocks.push(Block { insts, term });
    }
    graph
}

/// Whether the loop is wide, and whether some line tests bytes.
fn show(name: &str, graph: &Graph, tables: &mut Tables) {
    let is_ok = run(graph, Options::usual(), tables).is_ok();
    let f = &tables.middle.spare;
    let (mut wide, mut bytes) = (false, false);
    for inst in &f.insts[..f.ninsts] {
        if let Inst::Lanes { op, w, .. } = *inst {
            wide = true;
            bytes |= matches!(op, LaneOp::Test { .. }) && w == Width::W8;
        }
    }
    println!("{}: {}, wide {}, on bytes {}", name, is_ok, wide, bytes);
}

fn main() {
    let mut all = o3_worker::zeroed::tables().expect("room for the tables");
    show("alike", &picks(Cond::Eq), &mut all.passes);
    show("apart", &picks(Cond::Ne), &mut all.passes);
    show("in order", &picks(Cond::Ult), &mut all.passes);
}
