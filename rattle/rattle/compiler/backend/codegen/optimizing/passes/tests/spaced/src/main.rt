// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Fields of `f32` in long items are gathered for a quotient, and not for a sum.

use ids::{At, Class, Label};
use machine::{Float, Scale, Size, Width};
use mid::{Addr, Base, BinOp, Block, Cond, FloatOp, Index, Inst, Operand, Reg, Term, Test};
use o3_graph::{Callee, EMPTY, Graph, Target, between};
use o3_passes::{Options, Tables, run};

const TO: Reg = Reg { id: 0 };

const FROM: Reg = Reg { id: 1 };

const END: Reg = Reg { id: 2 };

const COUNT: Reg = Reg { id: 3 };

const TWICE: Reg = Reg { id: 4 };

const X: Reg = Reg { id: 5 };

const Y: Reg = Reg { id: 6 };

fn reg(reg: Reg) -> Operand {
    Operand::Reg { reg }
}

fn at(base: Reg, reg: Reg, scale: Scale, disp: i32) -> Addr {
    let (base, index) = (Base::Reg { reg: base }, Index::Scaled { reg, scale });
    Addr { base, index, disp }
}

fn add(dst: Reg, rhs: Operand) -> Inst {
    Inst::Bin {
        op: BinOp::Add,
        s: Size::S64,
        dst,
        lhs: reg(COUNT),
        rhs,
    }
}

/// The operation on two fields of each item of 16 bytes.
fn of_fields(op: FloatOp) -> Graph {
    let mut graph = Graph::new();
    graph.classes = vec![Class::Int; 5];
    graph.classes.extend([Class::Float; 2]);
    graph.results = vec![TO, FROM, END];
    graph.parameters = between(0, 3);
    graph.locations = [7, 6, 2].iter().map(|&n| At::Gpr { n }).collect();
    graph.callees.push(Callee {
        target: Target::Code,
        parameters: between(0, 3),
        results: EMPTY,
        leaves: false,
    });
    let w = Width::W32;
    let field = |dst, disp| Inst::Load {
        w,
        dst,
        addr: at(FROM, TWICE, Scale::X8, disp),
    };
    graph.instructions = vec![
        Inst::Move {
            dst: COUNT,
            src: Operand::Imm { bits: 0 },
        },
        add(TWICE, reg(COUNT)),
        field(X, 0),
        field(Y, 8),
        Inst::FloatBin {
            op,
            f: Float::F32,
            dst: X,
            lhs: X,
            rhs: Y,
        },
        Inst::Store {
            w,
            addr: at(TO, COUNT, Scale::X4, 0),
            src: reg(X),
        },
        add(COUNT, Operand::Imm { bits: 1 }),
    ];
    let test = Test::Int {
        cond: Cond::Ult,
        w: Width::W64,
        lhs: reg(COUNT),
        rhs: reg(END),
    };
    let (yes, no) = (Label { id: 1 }, Label { id: 2 });
    for (insts, term) in [
        (between(0, 1), Term::Jump { to: yes }),
        (between(1, 7), Term::Branch { test, yes, no }),
        (EMPTY, Term::Return { values: EMPTY }),
    ] {
        graph.blocks.push(Block { insts, term });
    }
    graph
}

fn show(name: &str, graph: &Graph, tables: &mut Tables) {
    let is_ok = run(graph, Options::usual(), tables).is_ok();
    let f = &tables.middle.spare;
    let on_lanes = |inst: &Inst| matches!(inst, Inst::Lanes { .. });
    let is_wide = f.insts[..f.ninsts].iter().any(on_lanes);
    println!("{}: {}, wide {}", name, is_ok, is_wide);
}

fn main() {
    let mut all = o3_worker::zeroed::tables().expect("room for the tables");
    show("a quotient", &of_fields(FloatOp::Div), &mut all.passes);
    show("a sum", &of_fields(FloatOp::Add), &mut all.passes);
}
