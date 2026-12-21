// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A test of 32 bytes before a loop runs on 256 bits only if the loop does.

use ids::{At, Class, Label};
use machine::{Scale, Size, Width};
use mid::{
    Addr, Base, BinOp, Block, Cond, Index, Inst, LaneOp, Operand, Reg, Term, Test, VectorOp,
};
use o3_graph::{Callee, EMPTY, Graph, Target, between};
use o3_passes::{Options, Tables, run};
use x64::{Long, Op};

const BYTES: Reg = Reg { id: 0 };

const OUT: Reg = Reg { id: 1 };

const END: Reg = Reg { id: 2 };

const COUNT: Reg = Reg { id: 3 };

fn reg(reg: Reg) -> Operand {
    Operand::Reg { reg }
}

fn number(bits: u64) -> Operand {
    Operand::Imm { bits }
}

fn fresh(graph: &mut Graph, class: Class) -> Reg {
    let id = graph.classes.len() as u32;
    graph.classes.push(class);
    Reg { id }
}

fn line(graph: &mut Graph, op: BinOp, s: Size, lhs: Reg, rhs: Operand) -> Reg {
    let (dst, lhs) = (fresh(graph, Class::Int), reg(lhs));
    graph.instructions.push(Inst::Bin {
        op,
        s,
        dst,
        lhs,
        rhs,
    });
    dst
}

fn lanes(graph: &mut Graph, op: LaneOp, class: Class, lhs: Reg, rhs: Reg) -> Reg {
    let (w, dst, lhs, rhs) = (Width::W8, fresh(graph, class), reg(lhs), reg(rhs));
    graph.instructions.push(Inst::Lanes {
        op,
        w,
        dst,
        lhs,
        rhs,
    });
    dst
}

/// Stores which of the 32 bytes from `COUNT` on are 0, or with `halves` of 1 which of 16.
fn zeros(graph: &mut Graph, halves: i32) {
    let (w, none) = (Width::W64, fresh(graph, Class::Float));
    let src = number(0);
    graph.instructions.push(Inst::Move { dst: none, src });
    let mut words = Vec::new();
    for k in 0..2 * halves {
        let addr = Addr {
            base: Base::Reg { reg: BYTES },
            index: Index::Scaled {
                reg: COUNT,
                scale: Scale::X1,
            },
            disp: 8 * k,
        };
        let dst = fresh(graph, Class::Float);
        graph.instructions.push(Inst::Load { w, dst, addr });
        words.push(dst);
    }
    let equal = LaneOp::Test { cond: Cond::Eq };
    for word in words.iter_mut() {
        *word = lanes(graph, equal, Class::Float, *word, none);
    }
    let tops = LaneOp::Vector { op: VectorOp::Tops };
    let mut bits = lanes(graph, tops, Class::Int, words[0], words[1]);
    if halves == 2 {
        let above = lanes(graph, tops, Class::Int, words[2], words[3]);
        let moved = line(graph, BinOp::Shl, Size::S64, above, number(16));
        bits = line(graph, BinOp::Or, Size::S64, bits, reg(moved));
    }
    let addr = Addr {
        base: Base::Reg { reg: OUT },
        index: Index::None,
        disp: 0,
    };
    let src = reg(bits);
    graph.instructions.push(Inst::Store { w, addr, src });
}

/// One test of 32 bytes, and then a loop whose tests have this many halves.
fn scans(halves: i32) -> Graph {
    let mut graph = Graph::new();
    graph.classes = vec![Class::Int; 4];
    graph.results = vec![BYTES, OUT, END];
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
    zeros(&mut graph, 2);
    let before = graph.instructions.len();
    graph.instructions.push(Inst::Bin {
        op: BinOp::Add,
        s: Size::S64,
        dst: COUNT,
        lhs: reg(COUNT),
        rhs: number(32),
    });
    zeros(&mut graph, halves);
    let test = Test::Int {
        cond: Cond::Ult,
        w: Width::W64,
        lhs: reg(COUNT),
        rhs: reg(END),
    };
    let (yes, no) = (Label { id: 1 }, Label { id: 2 });
    let rows = graph.instructions.len();
    for (insts, term) in [
        (between(0, before), Term::Jump { to: yes }),
        (between(before, rows), Term::Branch { test, yes, no }),
        (EMPTY, Term::Return { values: EMPTY }),
    ] {
        graph.blocks.push(Block { insts, term });
    }
    graph
}

/// Whether code outside loops takes the top bits of 256.
fn show(name: &str, graph: &Graph, tables: &mut Tables) {
    let is_ok = run(graph, Options::usual(), tables).is_ok();
    let f = &tables.back.selected;
    let mut wide = false;
    for block in &f.blocks[..f.nblocks] {
        let first = block.insts.first as usize;
        for inst in &f.insts[first..first + block.insts.len as usize] {
            if let wide_low::Inst::Op {
                op: Op::Long {
                    op: Long::Signs { .. },
                },
            } = inst
            {
                wide |= block.depth == 0;
            }
        }
    }
    println!("{}: {}, wide {}", name, is_ok, wide);
}

fn main() {
    let mut all = o3_worker::zeroed::tables().expect("room for the tables");
    show("before a wide loop", &scans(2), &mut all.passes);
    show("before a narrow loop", &scans(1), &mut all.passes);
}
