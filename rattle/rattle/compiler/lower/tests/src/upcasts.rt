// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use crate::fixture::Fixture;
use base::ItemId;
use known::admit_item;
use lower::{Context, Error, Lowered, Scratch};
use mir::{Rvalue, Statement, Term};
use types::{LangItem, Tested};

fn ids(names: &[&str]) -> Vec<ItemId> {
    let mut all = Vec::new();
    for &name in names {
        all.push(ItemId::root(name));
    }
    all
}

/// The terms that the upcast declares after the old witness, and then the one that it points to.
fn new_table(from: &[&str], to: &[&str]) -> Result<String, Error> {
    let mut it = Fixture::new();
    it.add_trait("A", None, false);
    it.add_trait("B", None, false);
    it.add_trait("Drop", Some(LangItem::Drop), false);
    it.add_trait("Send", None, true);
    let id = it.add_upcast(&ids(from), &ids(to));
    assert!(it.items.close().is_ok());

    let mut tested = Tested::new(&it.items);
    let mut marks = tested.marks();
    let declared = admit_item(&mut tested, &mut marks, id).expect("it is admitted");
    let mut out = Lowered::new();
    Context::item(declared, &mut Scratch::new(), &mut out)?;

    let mut text = String::new();
    let function = out.functions().first().expect("it is defined").1.get();
    for statement in function.body {
        if let Statement::WithWitness(_, _, terms, _, mut inside) = statement {
            for term in terms {
                match term {
                    Term::Part(whole, index) => text.push_str(&format!("{whole}.{index} ")),
                    Term::Impl(_, parts) => text.push_str(&format!("{parts:?} ")),
                    _ => panic!("a table is made of parts"),
                }
            }
            if let Some(Statement::Assign(_, Rvalue::TablePointer(term))) = inside.next() {
                text.push_str(&format!("-> {term}"));
            }
        }
    }
    Ok(text)
}

fn gives(from: &[&str], to: &[&str], expected: &str) -> bool {
    matches!(new_table(from, to), Ok(text) if text.as_str() == expected)
}

#[test]
fn shedding_a_marker_keeps_the_table() {
    assert!(gives(&["A", "Send"], &["A"], ""));
    assert!(gives(&["A", "Drop", "Send"], &["A", "Drop"], ""));
}

#[test]
fn one_trait_has_its_own_table() {
    assert!(gives(&["A", "B", "Drop"], &["B"], "2.3 -> 3"));
}

#[test]
fn any_other_dyn_has_a_bundle() {
    assert!(gives(
        &["A", "B", "Drop"],
        &["B", "Drop"],
        "2.0 2.1 2.3 [3, 4, 5] -> 6"
    ));
    assert!(gives(&["A", "Drop"], &["Drop"], "2.0 2.1 [3, 4] -> 5"));
    assert!(gives(&["A", "Drop", "Send"], &["Send"], "2.0 [3] -> 4"));
}

#[test]
fn a_lone_table_gives_only_its_type() {
    assert!(gives(&["A"], &["A", "Send"], ""));
    assert!(gives(&["A"], &["Send"], "2.0 [3] -> 4"));
    assert!(gives(&["A", "Send"], &["Send"], "2.0 [3] -> 4"));
    assert!(new_table(&["A"], &["A", "A"]).is_err());
}

#[test]
fn an_upcast_adds_no_bound() {
    assert!(matches!(
        new_table(&["A"], &["B"]),
        Err(Error::InvalidUpcast)
    ));
}
