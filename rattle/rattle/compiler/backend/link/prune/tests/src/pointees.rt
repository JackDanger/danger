// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What only a pointer to a function needs.

use crate::objects::{calls, code, declare, function, id, leaf, names, object_of, points_to};
use object::{Definition, Object, Symbol};
use pool::Pool;

fn plain_function() -> Vec<Definition> {
    let (descriptor, thunk) = (Symbol::Descriptors(id("f")), Symbol::Thunk(id("f")));
    vec![
        code(Symbol::Recipe(id("f")), "recipe", Some(descriptor)),
        code(thunk, "thunk", Some(function("f"))),
        leaf("f"),
        code(descriptor, "descriptor", Some(thunk)),
    ]
}

fn kept_beside(other: Object) -> String {
    let objects = [object_of(plain_function()), other];
    names(&link_prune::without_pointees(&objects, &Pool::new(1)))
}

#[test]
fn a_function_that_is_only_called_loses_them() {
    let caller = object_of(vec![calls("main", function("f"))]);
    assert_eq!(kept_beside(caller), "f main |");
}

#[test]
fn naming_any_of_them_keeps_all() {
    let all = [Symbol::Recipe, Symbol::Thunk, Symbol::Descriptors].map(|kind| kind(id("f")));
    for symbol in all {
        let whole = "recipe thunk f descriptor";
        let by_code = object_of(vec![calls("main", symbol)]);
        assert_eq!(kept_beside(by_code), format!("{whole} main |"));
        let by_pointer = object_of(vec![points_to("it", symbol)]);
        assert_eq!(kept_beside(by_pointer), format!("{whole} it |"));
        let by_import = Object::new(Vec::new(), vec![declare(symbol, "import")]);
        assert_eq!(kept_beside(by_import), format!("{whole} | import"));
    }
}

#[test]
fn an_item_with_no_descriptor_keeps_its_recipe() {
    let holder = object_of(vec![code(Symbol::Recipe(id("g")), "other", None)]);
    assert_eq!(kept_beside(holder), "f other |");
}
