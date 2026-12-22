// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use crate::fixture::{Fixture, Outcome, site};
use base::ItemId;
use body::{Callee, Home, Rvalue, Statement};
use lower::Error;
use types::Head;

fn has_intrinsic(name: &str, types: usize, operands: usize) -> bool {
    let mut it = Fixture::new();
    let (send, word) = (it.add_trait("Send", None, true), it.word());
    let id = it.add_intrinsic(name, &[send], types, operands);

    let mut terms = vec![it.ty(Head::BuiltIn(send), &[word])];
    for _ in 0..types {
        terms.push(word);
    }
    let arguments = it.builder.arguments(&[], &terms);
    it.call(Callee::Function(id, arguments), operands);

    let outcome = it.lower(1);
    assert!(outcome == Outcome::Lowered || outcome == Outcome::Failed(Error::UnknownIntrinsic(id)));
    outcome == Outcome::Lowered
}

#[test]
fn an_intrinsic_takes_what_the_spec_says() {
    assert!(has_intrinsic("size_of", 1, 0));
    assert!(!has_intrinsic("size_of", 2, 0));
    assert!(!has_intrinsic("size_of", 1, 1));
    assert!(!has_intrinsic("swap", 2, 2));
    assert!(has_intrinsic("retype", 3, 1));
}

#[test]
fn an_operation_on_lanes_takes_a_lane_type_and_a_count() {
    assert!(has_intrinsic("simd_and", 2, 2));
    assert!(has_intrinsic("simd_select", 3, 3));
    assert!(has_intrinsic("simd_mul_add", 2, 3));
    assert!(!has_intrinsic("simd_and", 1, 2));
    assert!(!has_intrinsic("simd_and", 2, 3));
    assert!(!has_intrinsic("simd_offset", 2, 2));
}

#[test]
fn select_and_unaligned_accesses_are_named() {
    assert!(has_intrinsic("select", 1, 3));
    assert!(!has_intrinsic("select", 1, 2));
    assert!(has_intrinsic("load_unaligned", 1, 1));
    assert!(has_intrinsic("store_unaligned", 1, 2));
    assert!(!has_intrinsic("store_unaligned", 2, 2));
    assert!(has_intrinsic("transmute", 2, 1));
    assert!(!has_intrinsic("transmute", 1, 1));
}

#[test]
fn black_box_is_named() {
    assert!(has_intrinsic("black_box", 1, 1));
    assert!(!has_intrinsic("black_box", 1, 2));
}

#[test]
fn only_an_atomic_has_an_ordering() {
    assert!(has_intrinsic("swap_seq_cst", 1, 2));
    assert!(has_intrinsic("offset", 1, 2));
    assert!(!has_intrinsic("offset_seq_cst", 1, 2));
}

#[test]
fn a_pointer_to_an_intrinsic_is_refused() {
    let mut it = Fixture::new();
    let (id, pointer) = (it.add_intrinsic("fence", &[], 0, 0), it.pointer(0));
    let (to, arguments) = (
        it.declare(pointer, Home::InLocal),
        it.builder.arguments(&[], &[]),
    );

    let callee = it.builder.callee(Callee::Function(id, arguments));
    it.builder
        .push(site(), Statement::Assign(to, Rvalue::ToPointer(callee)));
    assert!(it.lower(1) == Outcome::Failed(Error::PointerToIntrinsic(id)));
}

/// Calls the method of `Called`.
fn call_through(shown: &str, is_marker: bool) -> Outcome {
    let mut it = Fixture::new();
    it.add_trait("Other", None, false);
    let trait_id = it.add_trait("Called", None, is_marker);

    let witness = it.add_impl(ItemId::root(shown));
    let arguments = it.builder.arguments(&[], &[]);
    it.call(
        Callee::Method {
            witness,
            trait_id,
            index: 0,
            arguments,
        },
        1,
    );
    it.lower(1)
}

#[test]
fn a_witness_of_another_trait_is_refused() {
    assert!(call_through("Called", false) == Outcome::Lowered);
    assert!(call_through("Other", false) == Outcome::Refused);
}

#[test]
fn a_call_through_a_marker_is_refused() {
    assert!(call_through("Called", true) == Outcome::Refused);
}
