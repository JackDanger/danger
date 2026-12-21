// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use crate::vectors::lay_out;
use base::ItemId;
use layout::{ItemMap, Layouts};
use limits::CompilationConfig;
use mir::{
    BodyBuf, Entry, Function, GenericArg, Generics, IntTy, List, Operand, Rvalue, Statement, Term,
    TermBuf, Ty,
};
use x64_backend::{Scratch, Signatures};

fn check_compiled<'a>(
    function: &'a Function<'a>,
    layouts: &'a Layouts<'a>,
    signatures: &'a Signatures<'a>,
) -> Option<bool> {
    let (id, mut scratch) = (ItemId::root("f"), Scratch::new());
    match x64_backend::compile(id, function, layouts, signatures, true, &mut scratch) {
        Ok(compiled) => Some(compiled.slots.has_steps()),
        Err(_) => None,
    }
}

fn check_function<'a>(
    function: &'a Function<'a>,
    items: &'a ItemMap,
    signatures: &'a Signatures<'a>,
) -> Option<bool> {
    let layouts = lay_out(&function.generics, items)?;
    check_compiled(function, &layouts, signatures)
}

/// Whether a plain function that copies, measures and stores so many bytes needs the cache.
fn needs_cache(bytes: u64, signatures: &Signatures<'_>) -> Option<bool> {
    let mut terms = TermBuf::new();
    let array = terms.push(&Term::FixedArray(Ty::Int(IntTy::U8), bytes));
    let number = terms.push(&Term::Const(7));

    let (mut body, inside) = (BodyBuf::new(), BodyBuf::new());
    body.push(&Statement::Assign(1, Rvalue::Operand(Operand::Copy(0))));
    body.push(&Statement::Assign(2, Rvalue::SizeFrom(GenericArg::Known(array))));
    body.push(&Statement::Assign(2, Rvalue::ConstValue(number)));
    body.push(&Statement::WithStorage(3, Ty::Term(array), inside.as_body()));

    let parameters = [Ty::Term(array)];
    let variables = [Ty::Term(array), Ty::Usize, Ty::NonNull];
    let function = Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&parameters),
        result: Ty::Unit,
        variables: List::new(&variables),
        entry: Entry::Start,
        body: body.as_body(),
    };

    let items = ItemMap::new(CompilationConfig::default());
    check_function(&function, &items, signatures)
}

#[test]
fn a_plain_function_needs_the_cache_only_for_a_huge_value() {
    let none = Signatures::new();
    assert!(needs_cache(limits::MAX_FIXED_VALUE_BYTES, &none) == Some(false));
    assert!(needs_cache(limits::MAX_FIXED_VALUE_BYTES + 1, &none) == Some(true));
}
