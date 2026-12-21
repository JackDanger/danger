// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A case that training reached often is tested ahead of its table.

use ids::{At, Case, Class, Label};
use machine::Width;
use mid::{Addr, Base, Block, Index, Inst, Operand, Otherwise, Reg, Term};
use o3_graph::{Callee, EMPTY, Graph, Target, between};
use o3_passes::counts::{Trained, of_allocated, shape};
use o3_passes::{Options, Tables, run};

const ARMS: u32 = 8;

const PLACE: Reg = Reg { id: 0 };

const WORD: Reg = Reg { id: 1 };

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

/// Each arm stores the word somewhere else, and the last has two keys.
fn arms() -> Graph {
    let mut graph = Graph::new();
    graph.classes = vec![Class::Int; 2];
    graph.results = vec![PLACE, WORD];
    graph.parameters = between(0, 2);
    graph.locations = vec![At::Gpr { n: 7 }, At::Gpr { n: 6 }];
    graph.callees.push(Callee {
        target: Target::Code,
        parameters: between(0, 2),
        results: EMPTY,
        leaves: false,
    });
    let term = Term::Switch {
        on: WORD,
        cases: between(0, ARMS as usize + 1),
        otherwise: Otherwise::Stuck,
    };
    graph.blocks.push(Block { insts: EMPTY, term });
    let widths = [Width::W8, Width::W16, Width::W32, Width::W64];
    for arm in 0..ARMS {
        let to = Label { id: arm + 1 };
        graph.cases.push(Case {
            key: arm as u64,
            to,
        });
        let (row, w) = (arm as usize, widths[arm as usize % 4]);
        graph
            .instructions
            .push(store(w, 24 * (arm * arm) as i32, WORD));
        let term = Term::Return { values: EMPTY };
        graph.blocks.push(Block {
            insts: between(row, row + 1),
            term,
        });
    }
    let to = Label { id: ARMS };
    graph.cases.push(Case { key: 11, to });
    graph
}

fn show(name: &str, trained: Trained, tables: &mut Tables) {
    tables.back.trained = trained;
    let is_ok = run(&arms(), Options::usual(), tables).is_ok();
    let first = match tables.back.selected.blocks[0].term {
        wide_x64_low::Term::Jcc { yes, .. } => Some(yes.id),
        _ => None,
    };
    let counts = of_allocated(&tables.back);
    println!("{}: {}, first {:?}, counts {:?}", name, is_ok, first, counts);
}

fn main() {
    let mut all = o3_worker::zeroed::tables().expect("room for the tables");
    let tables = &mut all.passes;
    show("none", Trained::none(), tables);
    let shape = shape(&tables.back);
    let given = |counts: &[u8]| Trained::new(shape, counts);
    show("one is hot", given(&[12, 3, 4, 12, 3, 3, 9, 3, 3]), tables);
    show(
        "two keys are hot",
        given(&[12, 3, 4, 9, 3, 3, 9, 3, 11]),
        tables,
    );
    show("all alike", given(&[12, 9, 9, 9, 9, 9, 9, 9, 9]), tables);
    show("seldom", given(&[7, 3, 4, 7, 3, 3, 3, 3, 3]), tables);
}
