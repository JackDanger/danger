// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A blend of two bytes by weights that add up to 255 is divided in lanes of 16 bits.

use ids::{At, Class, Label};
use machine::{Scale, Size, Width};
use mid::{
    Addr, Base, BinOp, Block, Cond, DivOp, Index, Inst, LaneOp, Operand, Reg, Term, Test, VectorOp,
};
use o3_graph::{Callee, EMPTY, Graph, Target, between};
use o3_passes::{Options, Tables, run};

const TO: Reg = Reg { id: 0 };

const FROM: Reg = Reg { id: 1 };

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

fn at(reg: Reg, disp: i32) -> Addr {
    let index = Index::Scaled {
        reg: COUNT,
        scale: Scale::X1,
    };
    let base = Base::Reg { reg };
    Addr { base, index, disp }
}

fn byte(graph: &mut Graph, disp: i32) -> Operand {
    let (w, dst, addr) = (Width::W8, fresh(graph), at(FROM, disp));
    graph.instructions.push(Inst::Load { w, dst, addr });
    reg(dst)
}

fn line(graph: &mut Graph, op: BinOp, lhs: Operand, rhs: Operand) -> Operand {
    let (s, dst) = (Size::S32, fresh(graph));
    graph.instructions.push(Inst::Bin {
        op,
        s,
        dst,
        lhs,
        rhs,
    });
    reg(dst)
}

/// With `apart`, the second weight comes from another byte.
fn blends(apart: bool) -> Graph {
    let mut graph = Graph::new();
    graph.classes = vec![Class::Int; 4];
    graph.results = vec![TO, FROM, END];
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
    let (x, y) = (byte(&mut graph, 0), byte(&mut graph, 1000));
    let (weight, other) = (byte(&mut graph, 2000), byte(&mut graph, 3000));
    let of = if apart { other } else { weight };
    let rest = line(&mut graph, BinOp::Xor, of, number(255));
    let first = line(&mut graph, BinOp::Mul, x, weight);
    let second = line(&mut graph, BinOp::Mul, y, rest);
    let lhs = line(&mut graph, BinOp::Add, first, second);
    let dst = fresh(&mut graph);
    graph.instructions.push(Inst::Div {
        op: DivOp::Div,
        s: Size::S32,
        dst,
        lhs,
        rhs: number(255),
    });
    let (w, addr, src) = (Width::W8, at(TO, 0), reg(dst));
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

fn show(name: &str, graph: &Graph, tables: &mut Tables) {
    let is_ok = run(graph, Options::usual(), tables).is_ok();
    let f = &tables.middle.spare;
    let op = VectorOp::MulWide;
    let is_wide =
        |inst: &Inst| matches!(inst, Inst::Lanes { op: LaneOp::Vector { op: own }, .. } if *own == op);
    let wide = f.insts[..f.ninsts].iter().any(is_wide);
    println!("{}: {}, by wide products {}", name, is_ok, wide);
}

fn main() {
    let mut all = o3_worker::zeroed::tables().expect("room for the tables");
    show("one weight", &blends(false), &mut all.passes);
    show("two weights", &blends(true), &mut all.passes);
}
