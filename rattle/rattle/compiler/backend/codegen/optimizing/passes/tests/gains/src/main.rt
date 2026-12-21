// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checked lines on signed samples that a loop scales, shifts down and adds lose their tests.

use ids::{At, Class, Label};
use machine::{Scale, Size, Width};
use mid::{Addr, Base, BinOp, Block, Cond, Index, Inst, Operand, Reg, Term, Test};
use o3_graph::{Callee, EMPTY, Graph, Target, between};
use o3_passes::{Options, Tables, run};

const ITEMS: Reg = Reg { id: 0 };

const GAIN: Reg = Reg { id: 1 };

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

fn extended(graph: &mut Graph, from: Width, to: Size, src: Reg) -> Reg {
    let dst = fresh(graph);
    graph.instructions.push(Inst::Sext { from, to, dst, src });
    dst
}

fn is_below(graph: &mut Graph, lhs: Reg, rhs: Operand) -> Reg {
    let (dst, lhs) = (fresh(graph), reg(lhs));
    let (cond, w) = (Cond::Slt, Width::W32);
    let test = Test::Int { cond, w, lhs, rhs };
    graph.instructions.push(Inst::Set { dst, test });
    dst
}

/// Goes on to the block where the two are alike, and else stops.
fn alike(w: Width, lhs: Reg, rhs: Reg, on: u32) -> Term {
    let (cond, lhs, rhs) = (Cond::Ne, reg(lhs), reg(rhs));
    let test = Test::Int { cond, w, lhs, rhs };
    let (yes, no) = (Label { id: 5 }, Label { id: on });
    Term::Branch { test, yes, no }
}

/// Adds to each sample of this width its product with the gain, shifted down.
fn scales(w: Width, scale: Scale) -> Graph {
    let mut graph = Graph::new();
    graph.classes = vec![Class::Int; 4];
    graph.results = vec![ITEMS, GAIN, END];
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
    let gain = extended(&mut graph, Width::W32, Size::S64, GAIN);
    let addr = Addr {
        base: Base::Reg { reg: ITEMS },
        index: Index::Scaled { reg: COUNT, scale },
        disp: 0,
    };
    let dst = fresh(&mut graph);
    graph.instructions.push(Inst::Load { w, dst, addr });
    let sample = extended(&mut graph, w, Size::S64, dst);
    let product = line(&mut graph, BinOp::Mul, Size::S64, sample, reg(gain));
    let fitted = extended(&mut graph, Width::W32, Size::S64, product);
    let first = graph.instructions.len();
    let part = line(&mut graph, BinOp::Sar, Size::S32, product, number(12));
    let sum = line(&mut graph, BinOp::Add, Size::S32, sample, reg(part));
    let fell = is_below(&mut graph, sum, reg(sample));
    let owes = is_below(&mut graph, part, number(0));
    let second = graph.instructions.len();
    let src = reg(sum);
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
    let (yes, no) = (Label { id: 1 }, Label { id: 4 });
    for (insts, term) in [
        (between(0, 2), Term::Jump { to: yes }),
        (between(2, first), alike(Width::W64, fitted, product, 2)),
        (between(first, second), alike(Width::W8, fell, owes, 3)),
        (between(second, second + 2), Term::Branch { test, yes, no }),
        (EMPTY, Term::Return { values: EMPTY }),
        (EMPTY, Term::Stuck),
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
    show("16 bits", &scales(Width::W16, Scale::X2), &mut all.passes);
    show("32 bits", &scales(Width::W32, Scale::X4), &mut all.passes);
}
