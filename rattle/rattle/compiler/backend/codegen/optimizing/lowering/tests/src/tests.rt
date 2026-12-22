// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What large values need.

mod temporaries;
mod turned;

use base::ItemId;
use layout::{ItemMap, Layouts};
use limits::{CompilationConfig, MAX_FIXED_VALUE_BYTES, MAX_OFFSET};
use mir::{
    BodyBuf, Entry, Function, GenericArg, Generics, IntTy, List, Operand, Place, Rvalue, Statement,
    Term, TermBuf, Ty,
};
use to_mid::{Declined, lower};
use x64_backend::{Signatures, can_start};

/// Lowers a function that stores an uninitialized array of bytes through its parameter.
fn stores(bytes: u64, parameter_count: u32) -> Result<bool, Declined> {
    assert!(parameter_count <= 1);
    let mut terms = TermBuf::new();
    let array = parameter_count + terms.push(&Term::FixedArray(Ty::Int(IntTy::U8), bytes));
    let ty = Ty::Term(parameter_count + terms.push(&Term::MaybeUninit(Ty::Term(array))));

    let mut body = BodyBuf::new();
    let place = Place {
        pointer: Operand::Copy(0),
        ty,
        projections: List::empty(),
    };
    body.push(&Statement::Store(place, Operand::Constant(ty, 0)));
    body.push(&Statement::Return(Operand::Constant(Ty::Unit, 0)));

    let function = Function {
        generics: Generics {
            parameter_count,
            terms: terms.as_list(),
        },
        parameters: List::new(&[Ty::RawPointer]),
        result: Ty::Unit,
        variables: List::empty(),
        entry: Entry::Start,
        body: body.as_body(),
    };
    lowers(&function)
}

/// Lowers a plain function that takes an array of bytes, measures it and reads a constant.
fn measures(bytes: u64) -> Result<bool, Declined> {
    let mut terms = TermBuf::new();
    let array = terms.push(&Term::FixedArray(Ty::Int(IntTy::U8), bytes));
    let number = terms.push(&Term::Const(7));

    let mut body = BodyBuf::new();
    body.push(&Statement::Assign(1, Rvalue::SizeFrom(GenericArg::Known(array))));
    body.push(&Statement::Assign(1, Rvalue::AlignFrom(GenericArg::Known(array))));
    body.push(&Statement::Assign(1, Rvalue::ConstValue(number)));
    body.push(&Statement::Return(Operand::Constant(Ty::Unit, 0)));

    let parameters = [Ty::Term(array)];
    let function = Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&parameters),
        result: Ty::Unit,
        variables: List::new(&[Ty::Usize]),
        entry: Entry::Start,
        body: body.as_body(),
    };
    lowers(&function)
}

/// Says whether the code needs the cache.
fn lowers(function: &Function<'_>) -> Result<bool, Declined> {
    let items = ItemMap::new(CompilationConfig::default());
    let layouts = layouts_of(&function.generics, &items);
    lowers_with(function, &layouts, &Signatures::new())
}

fn lowers_with(
    function: &Function<'_>,
    layouts: &Layouts<'_>,
    signatures: &Signatures<'_>,
) -> Result<bool, Declined> {
    assert!(function.generics.parameter_count != 0 || can_start(function, layouts));
    let lowered = lower(ItemId::root("f"), function, layouts, signatures)?;
    Ok(lowered.slots.has_steps())
}

fn layouts_of<'a>(generics: &Generics<'_>, mut items: &'a ItemMap) -> Layouts<'a> {
    Layouts::new(generics, &mut items).expect("it names no item")
}

#[test]
fn a_constant_must_fit_in_a_frame() {
    for parameter_count in [0, 1] {
        assert_eq!(stores(64, parameter_count), Ok(false));
        assert_eq!(stores(MAX_OFFSET as u64, parameter_count), Ok(false));
        assert_eq!(
            stores(MAX_OFFSET as u64 + 1, parameter_count),
            Err(Declined::TooLarge)
        );
    }
}

#[test]
fn a_plain_function_needs_the_cache_only_for_a_huge_value() {
    assert_eq!(measures(MAX_FIXED_VALUE_BYTES), Ok(false));
    assert_eq!(measures(MAX_FIXED_VALUE_BYTES + 1), Ok(true));
}
