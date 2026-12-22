// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A comparison of words reads a narrower load in place.

use ids::{At, Class, Label, Run};
use machine::Width;
use mid::{Addr, Base, Block, Cond, Index, Inst, Operand, Reg, Term, Test};
use o3_graph::{Callee, EMPTY, Graph, Target, between};
use o3_passes::{Options, Tables, run};
use x64::{AluOp, Op, Rm};

const PLACE: Reg = Reg { id: 0 };

const BYTE: Reg = Reg { id: 1 };

fn main() {
    let mut all = o3_worker::zeroed::tables().expect("room for the tables");
    let tables = &mut all.passes;
    expect("an equal byte", folds(Cond::Eq, 3, tables));
    expect("a byte below a bound", folds(Cond::Ult, 200, tables));
    expect("not with a sign", !folds(Cond::Slt, 200, tables));
}

/// Stores to the argument, if the byte there passes the test.
fn tests(cond: Cond, bits: u64) -> Graph {
    let mut graph = Graph::new();
    graph.classes = vec![Class::Int; 2];
    graph.results.push(PLACE);
    graph.parameters = between(0, 1);
    graph.locations = vec![At::Gpr { n: 7 }];
    add_callee(&mut graph, between(0, 1));
    add_callee(&mut graph, EMPTY);

    let (w, src) = (Width::W8, Operand::Imm { bits: 0 });
    let addr = Addr {
        base: Base::Reg { reg: PLACE },
        index: Index::None,
        disp: 0,
    };
    let test = Test::Int {
        cond,
        w: Width::W64,
        lhs: Operand::Reg { reg: BYTE },
        rhs: Operand::Imm { bits },
    };
    let (yes, no) = (Label { id: 1 }, Label { id: 2 });
    let load = Inst::Load { w, dst: BYTE, addr };
    graph.instructions = vec![load, Inst::Store { w, addr, src }];
    let end = Term::Return { values: EMPTY };
    for (insts, term) in [
        (between(0, 1), Term::Branch { test, yes, no }),
        (between(1, 2), end),
        (EMPTY, end),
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

/// Whether the code compares memory with a number. Nothing is simplified first.
fn folds(cond: Cond, bits: u64, tables: &mut Tables) -> bool {
    let options = Options {
        simplifies: false,
        ..Options::usual()
    };
    let compiled = run(&tests(cond, bits), options, tables);
    assert!(compiled.is_ok());
    let f = &tables.back.allocated;
    f.insts[..f.ninsts].iter().any(compares_memory)
}

fn compares_memory(inst: &wide_low::Inst<Op>) -> bool {
    let wide_low::Inst::Op { op } = inst else {
        return false;
    };
    matches!(
        op,
        Op::AluImm {
            op: AluOp::Cmp,
            dst: Rm::Mem { .. },
            ..
        }
    )
}

fn expect(claim: &str, holds: bool) {
    assert!(holds, "{}", claim);
    println!("ok: {}", claim);
}
