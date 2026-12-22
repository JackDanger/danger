// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use crate::fixture::{Fixture, Outcome, site};
use base::ItemId;
use body::{Home, Statement};
use lower::Error;
use types::{Head, LangItem, Ty};

/// More levels than a thread's stack has room for frames.
const DEEP: u32 = 1_000_000;

fn lower_with(mut it: Fixture, head: Head, children: &[Ty]) -> Outcome {
    let ty = it.ty(head, children);
    it.declare(ty, Home::InLocal);
    it.lower(1)
}

fn array_with(count: usize) -> Outcome {
    let mut it = Fixture::new();
    let (word, two) = (it.word(), it.ty(Head::Number(2), &[]));
    let children = [word, two, word];
    lower_with(
        it,
        Head::Array,
        children.get(..count).expect("there are three"),
    )
}

#[test]
fn an_array_with_a_third_argument_is_refused() {
    assert!(array_with(2) == Outcome::Lowered);
    assert!(array_with(3) == Outcome::Refused);
}

#[test]
fn an_unknown_type_is_refused() {
    assert!(lower_with(Fixture::new(), Head::Never, &[]) == Outcome::Lowered);
    assert!(lower_with(Fixture::new(), Head::Unknown(0), &[]) == Outcome::Refused);
}

fn part_of_witness(is_marker: bool) -> Outcome {
    let mut it = Fixture::new();
    let trait_id = it.add_trait("Shown", None, is_marker);
    let witness = it.add_impl(trait_id);
    lower_with(it, Head::Part(0), &[witness])
}

#[test]
fn a_part_of_a_marker_is_refused() {
    assert!(part_of_witness(false) == Outcome::Lowered);
    assert!(part_of_witness(true) == Outcome::Refused);
}

#[test]
fn a_lang_item_may_not_have_a_built_in_types_id() {
    let mut it = Fixture::new();
    let id = it.add_type("{never}", Some(LangItem::Table));
    assert!(lower_with(it, Head::Never, &[]) == Outcome::Failed(Error::IdTaken(id)));
}

fn drop_beside(name: &str) -> Outcome {
    let mut it = Fixture::new();
    it.add_type(name, None);
    let (drop_trait, word) = (it.add_trait("Drop", Some(LangItem::Drop), false), it.word());
    let (witness, x) = (
        it.ty(Head::BuiltIn(drop_trait), &[word]),
        it.declare(word, Home::OnStack),
    );

    let place = it.builder.place_of(x);
    it.builder.begin_scope(site());
    it.builder.push(site(), Statement::Drop(place, witness));
    it.builder.end_scope(&[x]);
    it.lower(0)
}

#[test]
fn an_item_may_not_have_a_built_in_impls_id() {
    let id = ItemId::root("{drop nothing}");
    assert!(drop_beside("Other") == Outcome::Lowered);
    assert!(drop_beside("{drop nothing}") == Outcome::Failed(Error::IdTaken(id)));
}

#[test]
fn a_deeply_nested_type_is_lowered() {
    let mut it = Fixture::new();
    let mut ty = it.word();
    for _ in 0..DEEP {
        ty = it.ty(Head::MaybeUninit, &[ty]);
    }
    assert!(lower_with(it, Head::Tuple, &[ty]) == Outcome::Lowered);
}
