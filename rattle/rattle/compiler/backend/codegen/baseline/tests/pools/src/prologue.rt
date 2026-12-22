// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use base::ItemId;
use layout::{ItemMap, Layouts};
use limits::CompilationConfig;
use mir::{BodyBuf, Entry, Function, Generics, List, Ty};
use x64_backend::{Scratch, Signatures};

fn lay_out<'a>(generics: &Generics<'_>, mut items: &'a ItemMap) -> Option<Layouts<'a>> {
    Layouts::new(generics, &mut items).ok()
}

fn compiled_size<'a>(
    function: &'a Function<'a>,
    layouts: &'a Layouts<'a>,
    signatures: &'a Signatures<'a>,
) -> Option<usize> {
    let (id, mut scratch) = (ItemId::root("f"), Scratch::new());
    match x64_backend::compile(id, function, layouts, signatures, true, &mut scratch) {
        Ok(compiled) => Some(compiled.code.bytes().len()),
        Err(_) => None,
    }
}

fn size_with<'a>(
    function: &'a Function<'a>,
    items: &'a ItemMap,
    signatures: &'a Signatures<'a>,
) -> Option<usize> {
    let layouts = lay_out(&function.generics, items)?;
    compiled_size(function, &layouts, signatures)
}

/// The bytes of code for a function with two type parameters that does nothing.
fn code_size(variables: &[Ty], body: &BodyBuf, signatures: &Signatures<'_>) -> Option<usize> {
    let function = Function {
        generics: Generics {
            parameter_count: 2,
            terms: List::empty(),
        },
        parameters: List::new(&[]),
        result: Ty::Unit,
        variables: List::new(variables),
        entry: Entry::Start,
        body: body.as_body(),
    };

    let items = ItemMap::new(CompilationConfig::default());
    size_with(&function, &items, signatures)
}

fn alternating(pairs: u32) -> Vec<Ty> {
    let mut variables = Vec::new();
    for _ in 0..pairs {
        variables.push(Ty::Term(0));
        variables.push(Ty::Term(1));
    }
    variables
}

#[test]
fn more_variables_of_a_type_add_no_code() {
    let (body, none) = (BodyBuf::new(), Signatures::new());
    let (few, many) = (alternating(200), alternating(2000));

    let size = code_size(&few, &body, &none);
    assert!(size.is_some());
    assert!(code_size(&many, &body, &none) == size);
}
