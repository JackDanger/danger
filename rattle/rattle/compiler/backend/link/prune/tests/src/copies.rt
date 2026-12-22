// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A copy stays only if the program may make its callee's descriptor.

use crate::objects::{calls, declare, function, id, kept, leaf, object_of};
use object::{Code, Contents, Data, Definition, Field, Relocation, Symbol, declaration_of_copy};

fn declaration(copy: &str, callee: &str, argument: &str) -> Vec<Definition> {
    let own = declaration_of_copy(id(copy));
    let named = vec![
        Relocation::new(0, Field::Near, Symbol::Recipe(id(argument))),
        Relocation::new(4, Field::Near, Symbol::Recipe(id(callee))),
        Relocation::new(8, Field::Near, Symbol::Thunk(id(copy))),
    ];
    vec![
        Definition::new(
            declare(Symbol::Static(own), "marker"),
            Contents::Constant(Data::new(vec![0; 8], Vec::new(), 8))
        ),
        Definition::new(
            declare(Symbol::Recipe(own), "recipe"),
            Contents::Code(Code::new(vec![0; 12], named))
        ),
    ]
}

#[test]
fn a_copy_goes_if_its_argument_does() {
    let objects = vec![
        object_of(vec![
            calls("main", function("f")),
            leaf("f"),
            leaf("type"),
            leaf("copy")
        ]),
        object_of(declaration("copy", "f", "type")),
    ];
    assert_eq!(kept(objects), "main f |");
}

#[test]
fn one_copy_may_keep_another() {
    let objects = vec![
        object_of(vec![calls("main", function("f")), leaf("f"), leaf("type")]),
        object_of(vec![
            calls("outer", Symbol::Recipe(id("type"))),
            leaf("inner")
        ]),
        object_of(declaration("inner", "f", "type")),
        object_of(declaration("outer", "f", "f")),
    ];
    assert_eq!(
        kept(objects),
        "main f type outer inner marker recipe marker recipe |"
    );
}
