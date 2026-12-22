// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Half of a sum of two numbers of 32 bits is made in their own lanes, if the sum is of words.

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

/// Stores half of each item and a mix of it, added at size `s`.
fn halves(s: Size) -> Graph {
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
    let mix = line(&mut graph, BinOp::Xor, Size::S32, item, reg(OTHER));
    let sum = line(&mut graph, BinOp::Add, s, item, reg(mix));
    let dst = line(&mut graph, BinOp::Shr, Size::S64, sum, number(1));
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

/// Whether the loop is wide, and takes the shared bits, and has lanes of words.
fn show(name: &str, graph: &Graph, tables: &mut Tables) {
    let is_ok = run(graph, Options::usual(), tables).is_ok();
    let f = &tables.middle.spare;
    let (mut wide, mut ands, mut words) = (false, false, false);
    for inst in &f.insts[..f.ninsts] {
        if let Inst::Lanes { op, w, .. } = *inst {
            wide = true;
            ands |= matches!(op, LaneOp::Each { op: BinOp::And });
            words |= w == Width::W64;
        }
    }
    println!(
        "{}: {}, wide {}, shared bits {}, on words {}",
        name, is_ok, wide, ands, words
    );
}

fn main() {
    let mut all = o3_worker::zeroed::tables().expect("room for the tables");
    show("a sum of words", &halves(Size::S64), &mut all.passes);
    show("a sum that wraps", &halves(Size::S32), &mut all.passes);
}
