// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The greatest size of some `f64` is found on lanes by signed tests, and not with its sign.

use ids::{At, Class, Label};
use machine::{Float, Scale, Size, Width};
use mid::{
    Addr, Base, BinOp, Block, Cond, FloatCond, Index, Inst, LaneOp, Operand, Reg, Term, Test,
};
use o3_graph::{Callee, EMPTY, Graph, Target, between};
use o3_passes::{Options, Tables, run};

const FROM: Reg = Reg { id: 0 };

const END: Reg = Reg { id: 1 };

const COUNT: Reg = Reg { id: 2 };

const WORD: Reg = Reg { id: 3 };

const ITEM: Reg = Reg { id: 4 };

const MOST: Reg = Reg { id: 5 };

fn reg(reg: Reg) -> Operand {
    Operand::Reg { reg }
}

fn number(bits: u64) -> Operand {
    Operand::Imm { bits }
}

/// Keeps the greatest of the items under the mask, from `first` on, and stores it.
fn folds(mask: u64, first: u64, cond: FloatCond) -> Graph {
    let mut graph = Graph::new();
    graph.classes = vec![Class::Int; 4];
    graph.classes.extend([Class::Float; 2]);
    graph.results = vec![FROM, END];
    graph.parameters = between(0, 2);
    graph.locations = vec![At::Gpr { n: 7 }, At::Gpr { n: 6 }];
    graph.callees.push(Callee {
        target: Target::Code,
        parameters: between(0, 2),
        results: EMPTY,
        leaves: false,
    });
    let (base, w) = (Base::Reg { reg: FROM }, Width::W64);
    let at = |index| Addr {
        base,
        index,
        disp: 0,
    };
    let counted = Index::Scaled {
        reg: COUNT,
        scale: Scale::X8,
    };
    let bin = |op, s, dst, bits| Inst::Bin {
        op,
        s,
        dst,
        lhs: reg(dst),
        rhs: number(bits),
    };
    let set = |dst, src| Inst::Move { dst, src };
    graph.instructions = vec![
        set(COUNT, number(0)),
        set(MOST, number(first)),
        Inst::Load {
            w,
            dst: WORD,
            addr: at(counted),
        },
        bin(BinOp::And, Size::S64, WORD, mask),
        set(ITEM, reg(WORD)),
        set(MOST, reg(ITEM)),
        bin(BinOp::Add, Size::S64, COUNT, 1),
        Inst::Store {
            w,
            addr: at(Index::None),
            src: reg(MOST),
        },
    ];
    let above = Test::Float {
        cond,
        f: Float::F64,
        lhs: MOST,
        rhs: ITEM,
    };
    let more = Test::Int {
        cond: Cond::Ult,
        w: Width::W64,
        lhs: reg(COUNT),
        rhs: reg(END),
    };
    let to = |id| Label { id };
    let branch = |test, yes, no| Term::Branch {
        test,
        yes: to(yes),
        no: to(no),
    };
    for (insts, term) in [
        (between(0, 2), Term::Jump { to: to(1) }),
        (between(2, 5), branch(above, 2, 3)),
        (between(5, 6), Term::Jump { to: to(3) }),
        (between(6, 7), branch(more, 1, 4)),
        (between(7, 8), Term::Return { values: EMPTY }),
    ] {
        graph.blocks.push(Block { insts, term });
    }
    graph
}

fn show(name: &str, graph: &Graph, tables: &mut Tables) {
    let is_ok = run(graph, Options::usual(), tables).is_ok();
    let f = &tables.middle.spare;
    let chooses = |inst: &Inst| {
        matches!(
            inst,
            Inst::Lanes {
                op: LaneOp::Test {
                    cond: Cond::Sgt | Cond::Slt
                },
                ..
            }
        )
    };
    let on_words = f.insts[..f.ninsts].iter().any(chooses);
    println!("{}: {}, on words {}", name, is_ok, on_words);
}

fn main() {
    let mut all = o3_worker::zeroed::tables().expect("room for the tables");
    let tables = &mut all.passes;
    let (size, whole) = (u64::MAX >> 1, u64::MAX);
    show("sizes above", &folds(size, 0, FloatCond::Lt), tables);
    show("sizes from", &folds(size, 0, FloatCond::Le), tables);
    show("with signs", &folds(whole, 0, FloatCond::Lt), tables);
    show(
        "from a NaN",
        &folds(size, 0x7ff8 << 48, FloatCond::Lt),
        tables,
    );
}
