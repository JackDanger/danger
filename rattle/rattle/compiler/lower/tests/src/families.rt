// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use crate::fixture::{Fixture, Outcome};
use body::Home;
use known::admit_item;
use lower::{Context, Header, Kind};
use mir::Term;
use types::{FAMILY_TYPE, Head, Tested, Ty};

#[test]
fn a_familys_header_names_its_own_parts_past_the_hidden_ones() {
    let mut it = Fixture::new();
    let shown = it.add_trait("Shown", None, false);
    let family = it.add_family(shown);
    assert!(it.items.close().is_ok());

    let mut tested = Tested::new(&it.items);
    let mut marks = tested.marks();
    let declared = admit_item(&mut tested, &mut marks, family).expect("it is admitted");
    let described = declared.described().expect("it names its bounds");
    let Ok(Some(Header::Trait(signature, _))) = Context::typing_header(described) else {
        panic!("a family has a trait's header")
    };
    let Some(Kind::Witness(_, fixed)) = signature.kinds().last() else {
        panic!("its last part is a witness")
    };

    // The argument, the outer witness and `Self` come before the type.
    let (_, subject) = fixed.first().expect("the bound has a subject");
    let mut terms = signature.function().generics.terms;
    let position = subject.checked_sub(1).expect("it is no parameter");
    assert!(matches!(
        terms.nth(position as usize),
        Some(Term::Part(0, 3))
    ));
}

fn in_family() -> (Fixture, Ty) {
    let mut it = Fixture::new();
    let shown = it.add_trait("Shown", None, false);
    let family = it.add_family(shown);
    it.enter_family(family);
    let marker = it.add_trait("Marker", None, true);
    let witness = it.add_impl(marker);
    (it, witness)
}

fn lower_part_of(mut it: Fixture, whole: Ty) -> Outcome {
    let part = it.ty(Head::Part(FAMILY_TYPE), &[whole]);
    it.declare(part, Home::InLocal);
    it.lower(1)
}

fn applied_to(is_marker: bool) -> Outcome {
    let (mut it, marker) = in_family();
    let argument = if is_marker { marker } else { Ty::from_index(2) };
    let applied = it.ty(Head::Apply(1), &[Ty::from_index(1), argument]);
    lower_part_of(it, applied)
}

#[test]
fn a_marker_for_a_familys_type_is_refused() {
    assert!(applied_to(false) == Outcome::Lowered);
    assert!(applied_to(true) == Outcome::Refused);
}

#[test]
fn a_part_of_a_familys_own_witness_is_refused_in_a_body() {
    let (it, _) = in_family();
    assert!(lower_part_of(it, Ty::from_index(3)) == Outcome::Refused);
}
