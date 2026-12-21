// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Pairs of `f32` that go through one operation stay in their words in a wide loop.

use ids::{At, Class, Label};
use machine::{Float, Scale, Size, Width};
use mid::{Addr, Base, BinOp, Block, Cond, FloatOp, Index, Inst, LaneOp, Operand, Reg, Term, Test};
use o3_graph::{Callee, EMPTY, Graph, Target, between};
use o3_passes::{Options, Tables, run};

const TO: Reg = Reg { id: 0 };

const FROM: Reg = Reg { id: 1 };

const END: Reg = Reg { id: 2 };

const COUNT: Reg = Reg { id: 3 };

fn reg(reg: Reg) -> Operand {
    Operand::Reg { reg }
}

fn fresh(graph: &mut Graph, class: Class) -> Reg {
    let id = graph.classes.len() as u32;
    graph.classes.push(class);
    Reg { id }
}

fn at(reg: Reg, disp: i32) -> Addr {
    let index = Index::Scaled {
        reg: COUNT,
        scale: Scale::X8,
    };
    let base = Base::Reg { reg };
    Addr { base, index, disp }
}

fn bin(graph: &mut Graph, op: BinOp, dst: Reg, lhs: Reg, rhs: Operand) {
    let (s, lhs) = (Size::S64, reg(lhs));
    graph.instructions.push(Inst::Bin {
        op,
        s,
        dst,
        lhs,
        rhs,
    });
}

/// The operation on one field of both items, in a general register.
fn field(graph: &mut Graph, op: FloatOp, disp: i32) -> Reg {
    let (lhs, rhs) = (fresh(graph, Class::Float), fresh(graph, Class::Float));
    let (dst, word) = (fresh(graph, Class::Float), fresh(graph, Class::Int));
    for (dst, base) in [(lhs, TO), (rhs, FROM)] {
        let (w, addr) = (Width::W32, at(base, disp));
        graph.instructions.push(Inst::Load { w, dst, addr });
    }
    let f = Float::F32;
    graph.instructions.push(Inst::FloatBin {
        op,
        f,
        dst,
        lhs,
        rhs,
    });
    let src = reg(dst);
    graph.instructions.push(Inst::Move { dst: word, src });
    word
}

fn pairs(second: FloatOp) -> Graph {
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
    let src = Operand::Imm { bits: 0 };
    graph.instructions.push(Inst::Move { dst: COUNT, src });
    let low = field(&mut graph, FloatOp::Add, 0);
    let high = field(&mut graph, second, 4);
    bin(
        &mut graph,
        BinOp::Shl,
        high,
        high,
        Operand::Imm { bits: 32 },
    );
    bin(&mut graph, BinOp::Or, high, high, reg(low));
    let (w, addr, src) = (Width::W64, at(TO, 0), reg(high));
    graph.instructions.push(Inst::Store { w, addr, src });
    bin(
        &mut graph,
        BinOp::Add,
        COUNT,
        COUNT,
        Operand::Imm { bits: 1 },
    );
    let test = Test::Int {
        cond: Cond::Ult,
        w,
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

/// Whether some block stores 16 words or more, with nothing but the operation between.
fn show(name: &str, graph: &Graph, tables: &mut Tables) {
    let is_ok = run(graph, Options::usual(), tables).is_ok();
    let f = &tables.middle.spare;
    let mut stays = false;
    for block in &f.blocks[..f.nblocks] {
        let first = block.insts.first as usize;
        let (mut stores, mut floats, mut others) = (0, 0, 0);
        for inst in &f.insts[first..first + block.insts.len as usize] {
            match inst {
                Inst::Store { w: Width::W64, .. } => stores += 1,
                Inst::Lanes {
                    op: LaneOp::Float { .. },
                    ..
                } => floats += 1,
                Inst::Lanes { .. } => others += 1,
                _ => {}
            }
        }
        stays |= stores >= 16 && floats == stores && others == 0;
    }
    println!("{}: {}, in their words {}", name, is_ok, stays);
}

fn main() {
    let mut all = o3_worker::zeroed::tables().expect("room for the tables");
    let tables = &mut all.passes;
    show("two sums", &pairs(FloatOp::Add), tables);
    show("a sum and a product", &pairs(FloatOp::Mul), tables);
}
