// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use base::ItemId;
use layout::{ItemMap, Layouts};
use limits::{CompilationConfig, MAX_FLAT_VALUE_BYTES};
use mir::Operand::{Constant, Copy};
use mir::{
    BodyBuf, Entry, Function, FunctionRef, GenericArg, Generics, IntTy, List, PackedFunction,
    Rvalue, Statement, Term, TermBuf, Ty,
};
use x64_backend::Signatures;

/// It calls a method of the witness that its parameter leads to.
fn caller(witness: GenericArg, arguments: &[GenericArg]) -> PackedFunction {
    let (mut terms, mut body) = (TermBuf::new(), BodyBuf::new());
    terms.push(&Term::Type(Ty::Int(IntTy::U8)));
    let method = FunctionRef::Method(witness, ItemId::root("Trait"), 1, List::new(arguments));
    body.push(&Statement::Call(1, method, List::empty()));
    body.push(&Statement::Return(Constant(Ty::Unit, 0)));
    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[Ty::NonNull]),
        result: Ty::Unit,
        variables: List::new(&[Ty::Unit]),
        entry: Entry::Start,
        body: body.as_body(),
    })
}

fn compiles(function: &Function<'_>) -> bool {
    let items = ItemMap::new(CompilationConfig::default());
    let signatures = Signatures::new();
    let Ok(layouts) = Layouts::new(&function.generics, &mut &items) else {
        return false;
    };
    let mut flat = flat::Backend::new();
    flat.compile(ItemId::root("caller"), function, &layouts, &signatures)
        .is_some()
}

fn takes(witness: GenericArg, count: usize) -> bool {
    compiles(&caller(witness, &vec![GenericArg::Known(0); count]).get())
}

#[test]
fn it_takes_any_number_of_arguments_that_fits_a_value() {
    let most = MAX_FLAT_VALUE_BYTES as usize / 8;
    for count in [0, 1, 5, 6, most] {
        assert!(takes(GenericArg::FromTable(Copy(0)), count));
        assert!(takes(GenericArg::TablePart(Copy(0), 1), count));
    }
    assert!(!takes(GenericArg::FromTable(Copy(0)), most + 1));
}

#[test]
fn it_compares_the_witnesses_of_two() {
    let mut body = BodyBuf::new();
    let (left, right) = (
        GenericArg::FromTable(Copy(0)),
        GenericArg::FromTable(Copy(1)),
    );
    body.push(&Statement::Assign(2, Rvalue::IsSame(left, right)));
    body.push(&Statement::Return(Copy(2)));
    assert!(compiles(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: List::empty(),
        },
        parameters: List::new(&[Ty::NonNull, Ty::NonNull]),
        result: Ty::Bool,
        variables: List::new(&[Ty::Bool]),
        entry: Entry::Start,
        body: body.as_body(),
    }));
}

#[test]
fn an_argument_has_to_be_one_of_its_terms() {
    let witness = GenericArg::FromTable(Copy(0));
    assert!(!compiles(&caller(witness, &[GenericArg::Known(1)]).get()));
    assert!(!compiles(&caller(witness, &[witness]).get()));
}
