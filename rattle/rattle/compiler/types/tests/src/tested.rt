// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use base::{ItemId, Name};
use expecting::{ExpectInInterner, new_item};
use types::{
    Definition, Field, Form, FullName, Generics, Head, IntTy, Interner, Item, ItemKind, Items,
    Origin, ProofView, Tested, Variance, Variant, Visibility,
};

fn id(name: &str) -> ItemId {
    ItemId::root("app").child(name)
}

/// A struct with no parameters, so any variance is one too many.
fn data(name: &str, fields: &[&str], variances: Vec<Variance>) -> Item {
    let (mut table, mut all) = (Interner::new(0), Vec::new());
    for field in fields {
        let ty = table.intern(Head::Named(id(field)), &[], &[]);
        all.push(Field::new(Name::new(field), 0, Visibility::Public, false, ty));
    }
    let variant = Variant::new(Name::new(name), Form::Braces, all, false);
    new_item(
        FullName::root("app").child(name),
        Visibility::Public,
        None,
        table.finish(),
        Generics::new(Vec::new(), Vec::new(), Vec::new(), Vec::new(), 0),
        ItemKind::Type(Definition::new(
            Origin::Written,
            ProofView::Plain,
            false,
            false,
            None,
            variances,
            Vec::new(),
            vec![variant],
        )),
    )
}

#[test]
fn a_failure_reaches_only_what_leads_to_it() {
    let mut items = Items::new();
    items.insert(data("Sound", &["Loop"], Vec::new()));
    items.insert(data("Loop", &["Sound"], Vec::new()));
    items.insert(data("Odd", &[], vec![Variance::Covariant]));
    items.insert(data("Both", &["Sound", "Odd"], Vec::new()));

    let names = ["Sound", "Loop", "Odd", "Both", "Missing"];
    for first in names {
        let mut tested = Tested::new(&items);
        tested.reach(id(first));
        for name in names {
            assert_eq!(tested.reach(id(name)), name == "Sound" || name == "Loop");
        }
    }
}

fn is_sound_with_tag(tag: IntTy) -> bool {
    let mut definition = Definition::new(
        Origin::Written,
        ProofView::Plain,
        true,
        false,
        None,
        Vec::new(),
        Vec::new(),
        Vec::new(),
    );
    definition.set_discriminants(Some(tag), Vec::new());
    let mut items = Items::new();
    items.insert(new_item(
        FullName::root("app").child("Tagged"),
        Visibility::Public,
        None,
        Interner::new(0).finish(),
        Generics::new(Vec::new(), Vec::new(), Vec::new(), Vec::new(), 0),
        ItemKind::Type(definition),
    ));
    Tested::new(&items).reach(id("Tagged"))
}

#[test]
fn a_tag_has_at_most_64_bits() {
    assert!(is_sound_with_tag(IntTy::I64));
    assert!(!is_sound_with_tag(IntTy::I128));
}
