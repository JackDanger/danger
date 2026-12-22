// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The parts of a turn join before a carried vector takes them.

use ids::{At, Class, Label, Run};
use machine::{Scale, Size, Width};
use mid::{
    Addr, Base, BinOp, Block, Cond, Func, Index, Inst, LaneOp, Operand, Reg, Term, Test, VectorOp,
};
use o3_graph::{Callee, EMPTY, Graph, Target, between};
use o3_passes::{Options, Tables, run};

const PLACE: Reg = Reg { id: 0 };

const END: Reg = Reg { id: 1 };

const COUNT: Reg = Reg { id: 2 };

const CARRIED: Reg = Reg { id: 3 };

const PART: Reg = Reg { id: 4 };

fn main() {
    let mut all = o3_worker::zeroed::tables().expect("room for the tables");
    let tables = &mut all.passes;
    let least = LaneOp::Choose { cond: Cond::Ult };
    expect(
        "the least of the parts is found first",
        joins(least, tables),
    );
    let less = LaneOp::Each { op: BinOp::Sub };
    expect("what is taken away adds up first", joins(less, tables));
    let op = VectorOp::AndNot;
    let lacking = LaneOp::Vector { op };
    expect(
        "what doesn't associate keeps its order",
        !joins(lacking, tables),
    );
}

fn reg(reg: Reg) -> Operand {
    Operand::Reg { reg }
}

fn at(index: Index, disp: i32) -> Addr {
    let base = Base::Reg { reg: PLACE };
    Addr { base, index, disp }
}

/// Takes two words a turn into one vector, and stores it at the end.
fn folds(op: LaneOp) -> Graph {
    let mut graph = Graph::new();
    graph.classes = vec![
        Class::Int,
        Class::Int,
        Class::Int,
        Class::Float,
        Class::Float
    ];
    graph.results = vec![PLACE, END];
    graph.parameters = between(0, 2);
    graph.locations = vec![At::Gpr { n: 7 }, At::Gpr { n: 6 }];
    add_callee(&mut graph, between(0, 2));
    add_callee(&mut graph, EMPTY);

    let (w, index) = (
        Width::W64,
        Index::Scaled {
            reg: COUNT,
            scale: Scale::X1,
        },
    );
    let src = Operand::Imm { bits: 0 };
    graph.instructions.push(Inst::Move { dst: COUNT, src });
    graph.instructions.push(Inst::Load {
        w,
        dst: CARRIED,
        addr: at(Index::None, 0),
    });
    for disp in [8, 16] {
        let addr = at(index, disp);
        graph.instructions.push(Inst::Load { w, dst: PART, addr });
        graph.instructions.push(Inst::Lanes {
            op,
            w: Width::W32,
            dst: CARRIED,
            lhs: reg(CARRIED),
            rhs: reg(PART),
        });
    }
    graph.instructions.push(Inst::Bin {
        op: BinOp::Add,
        s: Size::S64,
        dst: COUNT,
        lhs: reg(COUNT),
        rhs: Operand::Imm { bits: 16 },
    });
    graph.instructions.push(Inst::Store {
        w,
        addr: at(Index::None, 0),
        src: reg(CARRIED),
    });
    let test = Test::Int {
        cond: Cond::Ult,
        w,
        lhs: reg(COUNT),
        rhs: reg(END),
    };
    let (yes, no) = (Label { id: 1 }, Label { id: 2 });
    for (insts, term) in [
        (between(0, 2), Term::Jump { to: yes }),
        (between(2, 7), Term::Branch { test, yes, no }),
        (between(7, 8), Term::Return { values: EMPTY }),
    ] {
        graph.blocks.push(Block { insts, term });
    }
    graph
}

fn add_callee(graph: &mut Graph, parameters: Run) {
    graph.callees.push(Callee {
        target: Target::Code,
        parameters,
        results: EMPTY,
        leaves: false,
    });
}

fn is_made_in_lanes(f: &Func, a: Operand) -> bool {
    let Operand::Reg { reg } = a else {
        return false;
    };
    let writes = |inst: &Inst| matches!(inst, Inst::Lanes { dst, .. } if dst.id == reg.id);
    f.insts[..f.ninsts].iter().any(writes)
}

/// Whether a line takes in what another line joined.
fn joins(op: LaneOp, tables: &mut Tables) -> bool {
    let compiled = run(&folds(op), Options::usual(), tables);
    assert!(compiled.is_ok());
    let f = &tables.middle.spare;
    let takes = |inst: &Inst| matches!(inst, Inst::Lanes { rhs, .. } if is_made_in_lanes(f, *rhs));
    f.insts[..f.ninsts].iter().any(takes)
}

fn expect(claim: &str, holds: bool) {
    assert!(holds, "{}", claim);
    println!("ok: {}", claim);
}
