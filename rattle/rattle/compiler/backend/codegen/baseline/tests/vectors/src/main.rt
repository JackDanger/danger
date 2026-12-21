// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Compiles test programs with only proved code for their vectors, into the folder that the argument
//! names. `runs` says that each has to agree with the interpreter.

use base::ItemId;
use layout::Layouts;
use mir::{AllStatements, Function, Local, Operand, Statement, Ty, VectorOp};
use test_programs::{Backend, FIRST_SCOPE_SEED, executable, orderings, samples, save};
use x64_backend::{Compiled, Refusal, Scratch, Signatures, compile};

const FIRST_SEED: u64 = 1;

const RETURNING: usize = 19;

const WITH_SCOPES: usize = 12;

const FORMS: [&str; 21] = [
    "each-lane",
    "all-ones-if",
    "lane-indices",
    "select",
    "fold",
    "get-lane",
    "set-lane",
    "shuffle",
    "shuffle-by",
    "swizzle",
    "to-bools",
    "to-bitmask",
    "from-array",
    "to-array",
    "reinterpret",
    "masked-load",
    "gather",
    "masked-store",
    "scatter",
    "sha256-rounds",
    "sha256-schedule",
];

#[derive(Drop)]
struct Proved {
    scratch: Scratch,
    /// How often each form is in proved code, by whether the number of lanes is known.
    fixed: [u64; 21],
    open: [u64; 21],
    /// Statements on a scope's own vectors.
    scoped: u64,
    /// Functions that have some other form with no proof.
    unproved: u64,
    refused: u64,
}

impl Backend for Proved {
    fn compile<'a>(
        &mut self,
        id: ItemId,
        function: &'a Function<'a>,
        layouts: &'a Layouts<'a>,
        signatures: &'a Signatures<'a>,
    ) -> Option<Compiled> {
        match compile(id, function, layouts, signatures, true, &mut self.scratch) {
            Ok(compiled) => {
                self.count(function, layouts);
                Some(compiled)
            }
            Err(Refusal::Unproved) => {
                self.unproved += 1;
                None
            }
            Err(_) => {
                self.refused += 1;
                None
            }
        }
    }
}

impl Proved {
    fn count(&mut self, function: &Function<'_>, layouts: &Layouts<'_>) {
        let mut types: Vec<Ty> = function.parameters.clone().collect();
        types.extend(function.variables.clone());

        for statement in AllStatements::new(function.body.clone()) {
            if let Statement::Vector(local, op) = statement {
                let (form, vector) = form_of(local, &op);
                match types.get(vector as usize).map(|ty| layouts.shape(*ty)) {
                    Some(Some(_)) => self.fixed[form] += 1,
                    Some(None) => self.open[form] += 1,
                    None => self.scoped += 1,
                }
            }
        }
    }
}

/// Its place in `FORMS`, and the local whose lanes it goes through.
fn form_of(local: Local, op: &VectorOp<'_>) -> (usize, Local) {
    let source = |operand: Operand| match operand {
        Operand::Copy(vector) => vector,
        _ => local,
    };

    match *op {
        VectorOp::EachLane(_) => (0, local),
        VectorOp::AllOnesIf(_) => (1, local),
        VectorOp::LaneIndices => (2, local),
        VectorOp::Select(..) => (3, local),
        VectorOp::Fold(_, _, lanes) => (4, source(lanes)),
        VectorOp::GetLane(lanes, _) => (5, source(lanes)),
        VectorOp::SetLane(..) => (6, local),
        VectorOp::Shuffle(..) => (7, local),
        VectorOp::ShuffleBy(..) => (8, local),
        VectorOp::Swizzle(..) => (9, local),
        VectorOp::ToBools(_) => (10, local),
        VectorOp::ToBitmask(lanes) => (11, source(lanes)),
        VectorOp::FromArray(_) => (12, local),
        VectorOp::ToArray(_) => (13, local),
        VectorOp::Reinterpret(_) => (14, local),
        VectorOp::MaskedLoad(..) => (15, local),
        VectorOp::Gather(..) => (16, local),
        VectorOp::MaskedStore(_, _, lanes) => (17, source(lanes)),
        VectorOp::Scatter(_, _, lanes) => (18, source(lanes)),
        VectorOp::Sha256Rounds(..) => (19, local),
        VectorOp::Sha256Schedule(_) => (20, local),
    }
}

fn main() {
    let mut backend = Proved {
        scratch: Scratch::new(),
        fixed: [0; 21],
        open: [0; 21],
        scoped: 0,
        unproved: 0,
        refused: 0,
    };
    for sample in samples(FIRST_SEED, RETURNING, 0) {
        save(
            &sample.name,
            executable(&sample.program, true, &mut backend),
        );
    }
    for sample in samples(FIRST_SCOPE_SEED, WITH_SCOPES, 0) {
        save(
            &format!("scopes-{}", sample.name),
            executable(&sample.program, true, &mut backend),
        );
    }
    if let Some(program) = orderings() {
        save("orderings", executable(&program, true, &mut backend));
    }

    for (form, name) in FORMS.iter().enumerate() {
        let (fixed, open) = (backend.fixed[form] > 0, backend.open[form] > 0);
        println!("{}: fixed {}, open {}", name, fixed, open);
    }
    println!("in scopes: {}", backend.scoped > 0);
    println!("refused: {}", backend.refused);
    eprintln!(
        "unproved {}, in scopes {}",
        backend.unproved, backend.scoped
    );
}
