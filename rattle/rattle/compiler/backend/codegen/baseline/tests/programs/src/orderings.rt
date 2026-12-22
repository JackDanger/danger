// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Folds a vector by comparing. An ordering is an `i8`, so it can be compared with the next lane.

use crate::generator::Generator;
use crate::program::{Fixed, Program};
use mir::BinaryOp::ThreeWay;
use mir::Operand::{Constant, Copy};
use mir::{IntTy, Statement, Term, Ty, VectorOp};

const ORDERING: Ty = Ty::Int(IntTy::I8);

pub fn folded_orderings() -> Program {
    let mut generator = Generator::new(0);
    generator.fixed_items();

    let byte = generator.scalar(Ty::Int(IntTy::U8));
    generator.begin_item(0, 0);
    generator.begin_body(&[], byte);
    for lanes in [1, 2, 4] {
        generator.fold_orderings(lanes);
    }
    generator.end_body(Fixed::Main.id(), Constant(Ty::Int(IntTy::U8), 0));

    std::mem::replace(
        &mut generator.program,
        Program {
            functions: Vec::new(),
            declarations: Vec::new(),
        },
    )
}

impl Generator {
    fn fold_orderings(&mut self, lanes: u32) {
        let vector = Ty::Term(self.add_term(Term::FixedSimd(ORDERING, lanes)));
        let (indices, total) = (self.local(vector), self.local(ORDERING));

        self.push(Statement::Vector(indices, VectorOp::LaneIndices));
        self.push(Statement::Vector(
            total,
            VectorOp::Fold(ThreeWay, Constant(ORDERING, 1), Copy(indices)),
        ));
        self.print_scalar(Copy(total), ORDERING);
    }
}
