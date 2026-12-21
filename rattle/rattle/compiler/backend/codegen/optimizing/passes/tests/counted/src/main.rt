// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Counts from training reach allocation and layout only if they are of the function, or find its
//! blocks by their marks.

use ids::{At, Class, Label};
use machine::Width;
use mid::{Addr, Base, Block, Cond, Index, Inst, Operand, Reg, Term, Test};
use o3_graph::{Callee, EMPTY, Graph, Target, between};
use o3_passes::counts::{Trained, marks, of_allocated, shape};
use o3_passes::{Options, Tables, run};

const PLACE: Reg = Reg { id: 0 };

const WORD: Reg = Reg { id: 1 };

const PICKED: Reg = Reg { id: 2 };

fn reg(reg: Reg) -> Operand {
    Operand::Reg { reg }
}

fn store(w: Width, disp: i32, src: Reg) -> Inst {
    let addr = Addr {
        base: Base::Reg { reg: PLACE },
        index: Index::None,
        disp,
    };
    let src = reg(src);
    Inst::Store { w, addr, src }
}

/// One arm stores, the other only moves, and both go on to a store.
fn arms() -> Graph {
    let mut graph = Graph::new();
    graph.classes = vec![Class::Int; 3];
    graph.results = vec![PLACE, WORD];
    graph.parameters = between(0, 2);
    graph.locations = vec![At::Gpr { n: 7 }, At::Gpr { n: 6 }];
    graph.callees.push(Callee {
        target: Target::Code,
        parameters: between(0, 2),
        results: EMPTY,
        leaves: false,
    });
    let (dst, src) = (PICKED, reg(WORD));
    graph.instructions = vec![
        store(Width::W32, 8, WORD),
        Inst::Move {
            dst,
            src: reg(PLACE),
        },
        Inst::Move { dst, src },
        store(Width::W64, 0, PICKED),
    ];
    let test = Test::Int {
        cond: Cond::Slt,
        w: Width::W64,
        lhs: reg(WORD),
        rhs: reg(PLACE),
    };
    let (yes, no, to) = (Label { id: 1 }, Label { id: 2 }, Label { id: 3 });
    for (insts, term) in [
        (EMPTY, Term::Branch { test, yes, no }),
        (between(0, 2), Term::Jump { to }),
        (between(2, 3), Term::Jump { to }),
        (between(3, 4), Term::Return { values: EMPTY }),
    ] {
        graph.blocks.push(Block { insts, term });
    }
    graph
}

fn show(name: &str, trained: Trained, tables: &mut Tables) {
    tables.back.trained = trained;
    let is_ok = run(&arms(), Options::usual(), tables).is_ok();
    let f = &tables.back.allocated;
    let depths: Vec<u8> = f.blocks[..f.nblocks].iter().map(|it| it.depth).collect();
    let counts = of_allocated(&tables.back);
    println!(
        "{}: {}, depths {:?}, counts {:?}",
        name, is_ok, depths, counts
    );
}

fn main() {
    let mut all = o3_worker::zeroed::tables().expect("room for the tables");
    let tables = &mut all.passes;
    show("none", Trained::none(), tables);
    let shape = shape(&tables.back);
    let given = Trained::new;
    show("the store is rare", given(shape, &[12, 3, 12, 12]), tables);
    show("the move was passed", given(shape, &[12, 3, 0, 12]), tables);
    show("the join was copied", given(shape, &[12, 3, 12]), tables);
    show("another shape", given(shape ^ 1, &[12, 3, 12, 12]), tables);
    show("too many", given(shape, &[12, 3, 12, 12, 1]), tables);
    show("none again", Trained::none(), tables);

    let own = marks(&tables.back, &arms());
    let (test, store, mover, join) = (own[0], own[1], own[2], own[3]);
    let marked = |counts: &[u8], marks: &[u16]| Trained::marked(shape ^ 1, counts, marks);
    for (name, trained) in [
        (
            "one went",
            marked(&[12, 5, 3, 12, 12], &[test, 0, store, mover, join]),
        ),
        (
            "two swapped",
            marked(&[12, 12, 3, 12], &[test, mover, store, join]),
        ),
        (
            "the store is new",
            marked(&[12, 8, 12], &[test, mover, join]),
        ),
        ("most runs went", marked(&[12, 20, 12], &[test, 0, join])),
    ] {
        show(name, trained, tables);
    }
}
