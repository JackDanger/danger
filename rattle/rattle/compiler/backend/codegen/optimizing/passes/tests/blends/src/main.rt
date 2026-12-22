// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A choice by a mask of lanes is one instruction, where tests made the mask.

use ids::{At, Class, Run};
use machine::Width;
use mid::{Addr, Base, BinOp, Block, Cond, Index, Inst, LaneOp, Operand, Reg, Term, VectorOp};
use o3_graph::{Callee, EMPTY, Graph, Target, between};
use o3_passes::{Options, Tables, run};
use x64::{Mix, Op};

const PLACE: Reg = Reg { id: 0 };

const AND: LaneOp = LaneOp::Each { op: BinOp::And };

const OR: LaneOp = LaneOp::Each { op: BinOp::Or };

const AND_NOT: LaneOp = LaneOp::Vector {
    op: VectorOp::AndNot,
};

fn main() {
    let mut all = o3_worker::zeroed::tables().expect("room for the tables");
    let tables = &mut all.passes;
    let above = LaneOp::Test { cond: Cond::Sgt };
    let sum = LaneOp::Each { op: BinOp::Add };
    expect("by a test", blends(above, 3, tables));
    expect("not by a sum", !blends(sum, 3, tables));
    expect("not by two masks", !blends(above, 1, tables));
}

fn word(disp: i32) -> Addr {
    Addr {
        base: Base::Reg { reg: PLACE },
        index: Index::None,
        disp,
    }
}

fn lanes(op: LaneOp, dst: u32, lhs: u32, rhs: u32) -> Inst {
    Inst::Lanes {
        op,
        w: Width::W32,
        dst: Reg { id: dst },
        lhs: Operand::Reg {
            reg: Reg { id: lhs },
        },
        rhs: Operand::Reg {
            reg: Reg { id: rhs },
        },
    }
}

/// Stores what `mask` of two words keeps of the first, with what `other` leaves of the second.
fn chooses(mask: LaneOp, other: u32) -> Graph {
    let mut graph = Graph::new();
    graph.classes = vec![Class::Float; 7];
    graph.classes[0] = Class::Int;
    graph.results.push(PLACE);
    graph.parameters = between(0, 1);
    graph.locations = vec![At::Gpr { n: 7 }];
    add_callee(&mut graph, between(0, 1));
    add_callee(&mut graph, EMPTY);

    let w = Width::W64;
    for (id, disp) in [(1, 0), (2, 64)] {
        let (dst, addr) = (Reg { id }, word(disp));
        graph.instructions.push(Inst::Load { w, dst, addr });
    }
    graph.instructions.push(lanes(mask, 3, 1, 2));
    graph.instructions.push(lanes(AND, 4, 3, 1));
    graph.instructions.push(lanes(AND_NOT, 5, other, 2));
    graph.instructions.push(lanes(OR, 6, 4, 5));
    let (addr, src) = (word(128), Operand::Reg { reg: Reg { id: 6 } });
    graph.instructions.push(Inst::Store { w, addr, src });
    graph.blocks.push(Block {
        insts: between(0, 7),
        term: Term::Return { values: EMPTY },
    });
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

/// Nothing is simplified first.
fn blends(mask: LaneOp, other: u32, tables: &mut Tables) -> bool {
    let options = Options {
        simplifies: false,
        ..Options::usual()
    };
    let compiled = run(&chooses(mask, other), options, tables);
    assert!(compiled.is_ok());
    let f = &tables.back.allocated;
    f.insts[..f.ninsts].iter().any(is_blend)
}

fn is_blend(inst: &wide_low::Inst<Op>) -> bool {
    let wide_low::Inst::Op { op } = inst else {
        return false;
    };
    matches!(op, Op::MixLanes { f: Mix::Tops, .. })
}

fn expect(claim: &str, holds: bool) {
    assert!(holds, "{}", claim);
    println!("ok: {}", claim);
}
