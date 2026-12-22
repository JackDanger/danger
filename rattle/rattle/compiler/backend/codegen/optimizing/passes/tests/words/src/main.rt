// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Loops over words whose lines the machine lacks on lanes, or has in fewer.

use ids::{At, Class, Label};
use machine::{Float, Scale, Size, Width};
use mid::{
    Addr, Base, BinOp, Block, Cond, FloatOp, Index, Inst, LaneOp, Operand, Reg, Term, Test, UnOp,
    VectorOp,
};
use o3_graph::{Callee, EMPTY, Graph, Target, between};
use o3_passes::{Options, Tables, run};

const TO: Reg = Reg { id: 0 };

const FROM: Reg = Reg { id: 1 };

const END: Reg = Reg { id: 2 };

const BY: Reg = Reg { id: 3 };

const COUNT: Reg = Reg { id: 4 };

const WORD: Reg = Reg { id: 5 };

const MADE: Reg = Reg { id: 6 };

const LOW: Reg = Reg { id: 7 };

const HIGH: Reg = Reg { id: 8 };

const TOPS: Reg = Reg { id: 9 };

fn reg(reg: Reg) -> Operand {
    Operand::Reg { reg }
}

fn at(reg: Reg) -> Addr {
    let index = Index::Scaled {
        reg: COUNT,
        scale: Scale::X8,
    };
    let base = Base::Reg { reg };
    Addr {
        base,
        index,
        disp: 0,
    }
}

/// Stores what the lines make of each word.
fn maps(class: Class, lines: &[Inst]) -> Graph {
    let mut graph = Graph::new();
    graph.classes = vec![Class::Int; 5];
    graph.classes.extend([class; 5]);
    graph.results = vec![TO, FROM, END, BY];
    graph.parameters = between(0, 4);
    graph.locations = [7, 6, 2, 1].iter().map(|&n| At::Gpr { n }).collect();
    graph.callees.push(Callee {
        target: Target::Code,
        parameters: between(0, 4),
        results: EMPTY,
        leaves: false,
    });
    let w = Width::W64;
    let src = Operand::Imm { bits: 0 };
    graph.instructions.push(Inst::Move { dst: COUNT, src });
    let src = Operand::Imm {
        bits: 0x4530_0000_4330_0000,
    };
    graph.instructions.push(Inst::Move { dst: TOPS, src });
    let (dst, addr) = (WORD, at(FROM));
    graph.instructions.push(Inst::Load { w, dst, addr });
    graph.instructions.extend_from_slice(lines);
    let (addr, src) = (at(TO), reg(MADE));
    graph.instructions.push(Inst::Store { w, addr, src });
    graph.instructions.push(Inst::Bin {
        op: BinOp::Add,
        s: Size::S64,
        dst: COUNT,
        lhs: reg(COUNT),
        rhs: Operand::Imm { bits: 1 },
    });
    let test = Test::Int {
        cond: Cond::Ult,
        w,
        lhs: reg(COUNT),
        rhs: reg(END),
    };
    let (yes, no) = (Label { id: 1 }, Label { id: 2 });
    let rows = graph.instructions.len();
    for (insts, term) in [
        (between(0, 2), Term::Jump { to: yes }),
        (between(2, rows), Term::Branch { test, yes, no }),
        (EMPTY, Term::Return { values: EMPTY }),
    ] {
        graph.blocks.push(Block { insts, term });
    }
    graph
}

fn shifts(rhs: Operand) -> Graph {
    let line = Inst::Bin {
        op: BinOp::Sar,
        s: Size::S64,
        dst: MADE,
        lhs: reg(WORD),
        rhs,
    };
    maps(Class::Int, &[line])
}

fn swaps() -> Graph {
    let line = Inst::Un {
        op: UnOp::SwapBytes,
        s: Size::S64,
        dst: MADE,
        src: WORD,
    };
    maps(Class::Int, &[line])
}

fn joins() -> Graph {
    let zip = |op, dst| Inst::Lanes {
        op: LaneOp::Vector { op },
        w: Width::W32,
        dst,
        lhs: reg(WORD),
        rhs: reg(TOPS),
    };
    let sum = Inst::FloatBin {
        op: FloatOp::Add,
        f: Float::F64,
        dst: MADE,
        lhs: LOW,
        rhs: HIGH,
    };
    let lines = [
        zip(VectorOp::ZipLow, LOW),
        zip(VectorOp::ZipHigh, HIGH),
        sum,
    ];
    maps(Class::Float, &lines)
}

/// The lines of each kind for each word, in the block that stores the most words.
fn show(name: &str, graph: &Graph, tables: &mut Tables) {
    let is_ok = run(graph, Options::usual(), tables).is_ok();
    let f = &tables.middle.spare;
    let mut most = [0u32; 6];
    for block in &f.blocks[..f.nblocks] {
        let first = block.insts.first as usize;
        let mut counts = [0u32; 6];
        for inst in &f.insts[first..first + block.insts.len as usize] {
            let kind = match inst {
                Inst::Store { .. } => 0,
                Inst::Lanes { op, .. } => match op {
                    LaneOp::Test { .. } => 1,
                    LaneOp::Vector { op: VectorOp::Shr } => 2,
                    LaneOp::Lookup { .. } => 3,
                    LaneOp::Float { .. } => 4,
                    _ => 5,
                },
                _ => 5,
            };
            counts[kind] += 1;
        }
        if counts[0] > most[0] {
            most = counts;
        }
    }
    let each = |kind: usize| most[kind] / most[0].max(1);
    println!(
        "{}: {}, tests {}, shifts {}, look-ups {}, sums {}",
        name,
        is_ok,
        each(1),
        each(2),
        each(3),
        each(4)
    );
}

fn main() {
    let mut all = o3_worker::zeroed::tables().expect("room for the tables");
    let tables = &mut all.passes;
    show("down by 3", &shifts(Operand::Imm { bits: 3 }), tables);
    show("down by 63", &shifts(Operand::Imm { bits: 63 }), tables);
    show("down by a register", &shifts(reg(BY)), tables);
    show("bytes swapped", &swaps(), tables);
    show("halves joined", &joins(), tables);
}
