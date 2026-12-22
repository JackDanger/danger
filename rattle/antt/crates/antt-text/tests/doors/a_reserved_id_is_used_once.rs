// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An id that `Globals::reserve` gave names one item at most, and that item cannot name itself (`docs/kernel/interface.md`, "Reserved ids").

use crate::common;
use crate::judged::judged;

use antt_terms::globals::PreparedItem;
use antt_terms::level::Level;
use antt_terms::syntax::{DefId, Tm, TmId};
use antt_terms::{Globals, StackBudget};
use common::*;
use std::panic::{AssertUnwindSafe, catch_unwind};

fn session() -> (Globals, TmId, TmId) {
    let g = judged(Globals::on(StackBudget::UNLIMITED));
    let [ty, body] = [1, 0].map(|n| universe(g.terms(), Level::constant(n)));
    (g, ty, body)
}

fn panics(misuse: impl FnOnce()) -> bool {
    catch_unwind(AssertUnwindSafe(misuse)).is_err()
}

#[test]
fn an_item_gets_the_id_that_was_reserved_for_it() {
    let (mut g, ty, body) = session();
    let [first, second] = [g.reserve(0), g.reserve(0)];
    g.next_is(0, second);
    let third = g.reserve(0);
    assert!(first < second && second < third);
    assert_eq!(
        g.add_definition("a", &[], ty, body).ok(),
        Some(DefId(second))
    );
    g.next_is(0, first);
    assert_eq!(
        g.add_definition("b", &[], ty, body).ok(),
        Some(DefId(first))
    );
    assert_eq!(
        g.add_definition("c", &[], ty, body).ok(),
        Some(DefId(third + 1))
    );
}

#[test]
fn an_id_that_was_not_reserved_is_not_taken() {
    let (mut g, ty, body) = session();
    let held = g.add_definition("a", &[], ty, body).expect("admitted").0;
    assert!(g.add_definition("refused", &[], body, ty).is_err());
    for id in [held, held + 1, held + 2] {
        assert!(panics(|| g.next_is(0, id)), "{id}");
    }
    let of_a_record = g.reserve(2);
    assert!(panics(|| g.next_is(1, of_a_record)));
}

#[test]
fn the_id_of_a_refused_item_is_not_taken_again() {
    let (mut g, ty, body) = session();
    let id = g.reserve(0);
    g.next_is(0, id);
    assert!(panics(|| g.next_is(0, id)));
    assert!(g.add_definition("refused", &[], body, ty).is_err());
    assert!(panics(|| g.next_is(0, id)));
}

#[test]
fn a_definition_does_not_name_its_own_reserved_id() {
    let (mut g, ty, _) = session();
    let id = g.reserve(0);
    let itself = g.terms().add(Tm::Def(DefId(id), levels(g.terms(), &[])));
    g.next_is(0, id);
    assert!(g.add_definition("circle", &[], ty, itself).is_err());
}

#[test]
fn a_load_takes_no_item_whose_id_was_reserved() {
    let (mut g, ty, _) = session();
    let id = g.reserve(0);
    let itself = g.terms().add(Tm::Def(DefId(id), levels(g.terms(), &[])));
    g.next_is(0, id);
    let circle = PreparedItem::Def(g.prepare_definition("circle", &[], ty, itself));
    assert!(panics(|| drop(g.begin_checking(&[&circle]))));

    let (mut g, ..) = session();
    g.next_is(2, g.reserve(2));
    let record = PreparedItem::Record(g.prepare_record(&empty_record("R")));
    assert!(panics(|| drop(g.begin_checking(&[&record]))));
}

#[test]
fn a_load_takes_no_item_that_an_earlier_one_could_name() {
    let (mut g, ty, body) = session();
    let low = g.reserve(1);
    let earlier = PreparedItem::Data(g.prepare_data(plain("A", vec![])));
    let between = PreparedItem::Def(g.prepare_definition("b", &[], ty, body));
    g.next_is(1, low);
    let later = PreparedItem::Data(g.prepare_data(plain("C", vec![])));
    assert!(panics(|| drop(
        g.begin_checking(&[&earlier, &between, &later])
    )));
}

#[test]
fn a_prepared_id_and_another_hands_are_not_taken() {
    let (mut g, ty, body) = session();
    let (hand, reserved) = (g.hand(), g.reserve(0));
    assert!(panics(|| hand.next_is(0, reserved)));
    let prepared = g.prepare_definition("a", &[], ty, body).id().0;
    assert!(panics(|| g.next_is(0, prepared)));
    assert!(panics(|| hand.next_is(0, prepared)));
}
