// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which operand of a float operation a number is.

use super::layouts_of;
use base::ItemId;
use layout::ItemMap;
use limits::CompilationConfig;
use mid::Inst;
use mir::{
    BinaryOp, BodyBuf, Entry, Format, Function, Generics, List, Mode, Operand, Rvalue, Statement,
    Ty,
};
use to_mid::lower;
use x64_backend::{Signatures, can_start};

const FLOAT: Ty = Ty::MaybeNan(Format::Binary64);

const HALF: u64 = 0x3FE0_0000_0000_0000;

const NAN: u64 = 0x7FF8_0000_0000_0001;

/// Whether the parameter comes first in the code for the number, perhaps in a variable, on the left
/// and the parameter on the right.
fn is_turned(op: BinaryOp, number: u64, is_named: bool) -> bool {
    let mut left = Operand::Constant(FLOAT, number);
    let mut body = BodyBuf::new();
    if is_named {
        body.push(&Statement::Assign(2, Rvalue::Operand(left)));
        left = Operand::Copy(2);
    }
    let value = Rvalue::Binary(op, FLOAT, left, Operand::Copy(0));
    body.push(&Statement::Assign(1, value));
    body.push(&Statement::Return(Operand::Copy(1)));

    let function = Function {
        generics: Generics {
            parameter_count: 0,
            terms: List::empty(),
        },
        parameters: List::new(&[FLOAT]),
        result: FLOAT,
        variables: List::new(&[FLOAT, FLOAT]),
        entry: Entry::Start,
        body: body.as_body(),
    };
    let items = ItemMap::new(CompilationConfig::default());
    let layouts = layouts_of(&function.generics, &items);
    let signatures = Signatures::new();
    assert!(can_start(&function, &layouts));
    let lowered = lower(ItemId::root("f"), &function, &layouts, &signatures).expect("it is plain");
    for line in &lowered.graph.instructions {
        if let Inst::FloatBin { lhs, .. } = *line {
            return lhs.id == 0;
        }
    }
    false
}

#[test]
fn a_number_goes_right_in_a_sum_or_a_product() {
    for is_named in [false, true] {
        assert!(is_turned(BinaryOp::Add(Mode::Strict), HALF, is_named));
        assert!(is_turned(BinaryOp::Mul(Mode::Strict), HALF, is_named));
    }
}

#[test]
fn a_nan_stays_left_and_so_does_a_number_in_a_difference() {
    for is_named in [false, true] {
        assert!(!is_turned(BinaryOp::Add(Mode::Strict), NAN, is_named));
        assert!(!is_turned(BinaryOp::Sub(Mode::Strict), HALF, is_named));
    }
}
