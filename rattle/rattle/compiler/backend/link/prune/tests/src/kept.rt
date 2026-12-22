// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One test for each reason to stay.

use crate::objects::{
    calls, code, declare, function, id, impl_with_constant, kept, kept_in, leaf, object_of,
    points_to,
};
use base::Name;
use limits::ITEMS_PER_PRUNING_SEARCH;
use object::{Declaration, Object, Runtime, Symbol};

#[test]
fn calls_and_pointers_are_followed_across_objects() {
    let objects = vec![
        object_of(vec![
            calls("unused", function("main")),
            leaf("last"),
            points_to("table", function("last")),
        ]),
        object_of(vec![calls("main", Symbol::Static(id("table")))]),
    ];
    assert_eq!(kept(objects), "last table main |");
}

/// The linker has to see that the second object calls what it doesn't import.
#[test]
fn objects_stay_apart() {
    let objects = vec![
        object_of(vec![leaf("below"), leaf("unused")]),
        object_of(vec![calls("main", function("below"))]),
    ];
    assert_eq!(kept_in(objects, 1), "main");
}

#[test]
fn an_item_stays_whole_and_in_order() {
    let objects = vec![object_of(vec![
        code(
            Symbol::Recipe(id("f")),
            "recipe",
            Some(Symbol::Thunk(id("g")))
        ),
        code(Symbol::Thunk(id("f")), "thunk", None),
        leaf("f"),
        leaf("unused"),
        calls("g", function("f")),
        calls("main", Symbol::Descriptors(id("f"))),
    ])];
    assert_eq!(kept(objects), "recipe thunk f g main |");
}

#[test]
fn a_routine_stays_with_what_it_calls() {
    let objects = vec![object_of(vec![
        code(
            Symbol::Runtime(Runtime::Panic),
            "panic",
            Some(function("f"))
        ),
        leaf("f"),
    ])];
    assert_eq!(kept(objects), "panic f |");
}

#[test]
fn an_impl_keeps_its_constants() {
    let objects = vec![object_of(vec![
        calls("main", Symbol::Recipe(id("impl"))),
        impl_with_constant("impl", "CONSTANT"),
        points_to("CONSTANT", function("main")),
        impl_with_constant("unused", "OTHER"),
        points_to("OTHER", function("main")),
    ])];
    assert_eq!(kept(objects), "main impl CONSTANT |");
}

#[test]
fn an_item_that_is_defined_twice_stays() {
    let objects = vec![
        object_of(vec![leaf("f")]),
        object_of(vec![leaf("f"), leaf("g")]),
    ];
    assert_eq!(kept(objects), "f f |");
}

#[test]
fn only_the_imports_that_were_matched_go() {
    let stale = Declaration::new(
        function("changed"),
        Name::new("changed"),
        b"earlier".to_vec(),
    );
    let imports = vec![
        declare(function("same"), "same"),
        stale,
        declare(function("missing"), "missing"),
        declare(Symbol::Thunk(id("plain")), "plain"),
        declare(Symbol::Runtime(Runtime::Copy), "limits"),
    ];
    let objects = vec![
        object_of(vec![leaf("same"), leaf("changed"), leaf("plain")]),
        Object::new(Vec::new(), imports),
    ];
    assert_eq!(
        kept(objects),
        "changed plain | changed missing plain limits"
    );
}

#[test]
fn a_chain_is_followed_past_one_search() {
    let length = 2 * ITEMS_PER_PRUNING_SEARCH;
    let mut chain = vec![leaf("unused"), calls("main", function("0"))];
    let mut expected = String::from("main");
    for index in 0..length {
        let (name, next) = (format!("{index}"), format!("{}", index + 1));
        chain.push(calls(&name, function(&next)));
        expected.push_str(&format!(" {name}"));
    }
    assert_eq!(kept(vec![object_of(chain)]), format!("{expected} |"));
}
