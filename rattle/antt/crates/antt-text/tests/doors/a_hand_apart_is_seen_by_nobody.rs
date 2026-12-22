// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A hand whose items never settle (`Globals::hand_apart`).

use crate::common;
use crate::judged::judged;

use antt_terms::syntax::{ConRef, Tm};
use antt_terms::{ErrorKind, Globals, StackBudget};
use common::*;
use std::panic::{AssertUnwindSafe, catch_unwind};

#[test]
fn its_items_and_names_are_its_own() {
    let mut g = judged(Globals::on(StackBudget::UNLIMITED));
    let two = two(&mut g);
    let (mut one, mut other) = (g.hand_apart(), g.hand_apart());
    let made = [&mut one, &mut other].map(|hand| {
        let ty = sort(hand.terms(), two, &[], &[]);
        let a = point(hand.terms(), two, 0, &[]);
        let f = hand.add_definition("f", &[], ty, a).expect("f");
        let [x, y] = ["X", "Y"].map(|it| hand.add_data(&plain(it, vec![constant("c")])));
        assert!(hand.tail().is_empty() && hand.add_definition("f", &[], ty, a).is_err());
        hand.begin_group();
        hand.add_data(&plain("Z", vec![constant("c")])).expect("Z");
        hand.end_group(false);
        let [x, y] = [x, y].map(|it| ConRef {
            data: it.expect("a free name"),
            con: 0,
        });
        assert_eq!(hand.cons_named("c"), [x, y]);
        assert!(hand.items().con_name_shared(x) && !hand.name_taken("Z"));
        (ty, f)
    });
    assert_eq!(
        [&one, &other].map(|it| it.lookup("f")),
        made.map(|it| Some(it.1))
    );
    let (ty, f) = made[0];
    let mut below = one.hand();
    for reader in [&mut g, &mut other, &mut below] {
        let named = reader.terms().add(Tm::Def(f, levels(reader.terms(), &[])));
        let refused = reader
            .add_definition("g", &[], ty, named)
            .expect_err("hidden");
        assert_eq!(refused.kind, ErrorKind::UnknownDefinition);
    }
    assert!(!["f", "X", "c"].iter().any(|it| g.name_taken(it)));
    let a = point(g.terms(), two, 0, &[]);
    let later = g.add_definition("later", &[], ty, a).expect("free");
    assert_eq!(one.lookup("later"), Some(later));
    (g.add_data(&plain("S", vec![constant("c")]))).expect("free");
    assert_eq!(one.cons_named("c").len(), 3);
}

#[test]
fn it_promises_nothing() {
    let mut g = judged(Globals::on(StackBudget::UNLIMITED));
    let two = two(&mut g);
    let ty = sort(g.terms(), two, &[], &[]);
    let owes = |g: &mut Globals| {
        g.begin_group();
        g.add_owing(&mut Default::default(), "f", &[], ty)
            .expect("f");
        g.promise()
    };
    let mut hand = g.hand_apart();
    assert!(catch_unwind(AssertUnwindSafe(|| owes(&mut hand))).is_err());
    assert!(catch_unwind(AssertUnwindSafe(|| hand.promise())).is_err());
    let promise = owes(&mut g).expect("a free name");
    let mut hand = g.hand_apart();
    assert!(catch_unwind(AssertUnwindSafe(|| hand.begin(promise))).is_err());
    assert!(catch_unwind(AssertUnwindSafe(|| hand.done())).is_err());
    let a = point(hand.terms(), two, 0, &[]);
    hand.add_definition("h", &[], ty, a).expect("a free name");
    assert!(!g.name_taken("h"));
}
