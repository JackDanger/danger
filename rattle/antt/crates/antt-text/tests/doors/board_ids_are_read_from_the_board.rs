// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A load's items are seen by nobody else until they are installed; nothing is installed, and no second load begun, while a
//! load is in flight.
use crate::build::*;
use crate::data::nat_sig;
use antt_terms::globals::{ItemRef, PreparedItem};
use antt_terms::record::RecordSig;
use antt_terms::stack::StackBudget;

fn ty(g: &Globals, l: u32) -> TmId {
    g.terms().add(Tm::Type(g.terms().level(Level::constant(l))))
}

fn define(g: &mut Globals, name: &str) -> DefId {
    let (t, b) = (ty(g, 1), ty(g, 0));
    g.add_definition(name, &[], t, b).expect("admitted")
}

fn prepare(g: &mut Globals, name: &str) -> PreparedItem {
    let (t, b) = (ty(g, 1), ty(g, 0));
    PreparedItem::Def(g.prepare_definition(name, &[], t, b))
}

fn empty_record(name: &str) -> RecordSig {
    RecordSig {
        name: name.into(),
        level_names: vec![],
        level: Level::constant(0),
        params: vec![],
        fields: vec![],
    }
}

fn check(load: &antt_terms::globals::Checking, item: PreparedItem) {
    (load.worker(StackBudget::UNLIMITED).check(item).verdict).expect("well typed");
}

/// A load's rows are its own until they are installed, and nobody's if it is dropped.
#[test]
fn what_a_load_has_checked_is_seen_once_it_is_installed() {
    let mut g = globals();
    for finish in [false, true] {
        let items = [
            prepare(&mut g, "B"),
            PreparedItem::Data(g.prepare_data(nat_sig())),
            PreparedItem::Record(g.prepare_record(&empty_record("R"))),
        ];
        let ids: Vec<ItemRef> = items.iter().map(PreparedItem::item).collect();
        let load = g.begin_checking(&items.iter().collect::<Vec<_>>());
        items.into_iter().for_each(|item| check(&load, item));
        let seen = |g: &Globals| ids.iter().filter_map(|it| g.items().name_of(*it)).count();
        assert_eq!(seen(&g), 0);
        if finish {
            assert_eq!(g.finish_checking(load), 3);
        } else {
            drop(load);
            g.abandon_prepared();
        }
        assert_eq!(seen(&g), if finish { 3 } else { 0 });
    }
}

/// What wants the tables to itself does not get them while a load is in flight. (The one-shot doors refuse at their entry:
/// `foreign_prepared.rs`.)
#[test]
#[should_panic(expected = "nothing can be installed while a load of this session is being checked")]
fn nothing_is_installed_while_a_load_is_in_flight() {
    let mut g = globals();
    let _load = g.begin_checking(&[]);
    let _ = g.carrying(Box::new(()));
}

#[test]
#[should_panic(expected = "a load of this session is already being checked")]
fn a_second_load_is_not_begun_while_one_is_in_flight() {
    let mut g = globals();
    let _load = g.begin_checking(&[]);
    let _ = g.begin_checking(&[]);
}

/// A load is in flight from `begin_checking` to `finish_checking`, or to the drop of its `Checking`
/// (a driver that unwound), after which the session's doors work again; a `Checking` that is
/// forgotten keeps it in flight. (This held before the count was one of its own, too: no test
/// outside globals.rs can tell the two counts apart.)
#[test]
fn a_load_is_in_flight_while_its_checking_lives() {
    let mut g = globals();
    assert!(!g.load_in_flight());
    let load = g.begin_checking(&[]);
    assert!(g.load_in_flight());
    assert_eq!(g.finish_checking(load), 0);
    assert!(!g.load_in_flight());
    let dropped = g.begin_checking(&[]);
    assert!(g.load_in_flight());
    drop(dropped);
    assert!(!g.load_in_flight());
    define(&mut g, "after");
    #[expect(
        clippy::mem_forget,
        reason = "the test asks what the kernel does after a leak"
    )]
    std::mem::forget(g.begin_checking(&[]));
    assert!(g.load_in_flight());
}
