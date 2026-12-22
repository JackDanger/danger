// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Enums and arrays as values and in memory, and where a NaN gets its bits.

use crate::build::*;
use interpreter::{Fault, Options, Outcome, Program};
use mir::{BinaryOp, Format, Intrinsic, List, Mode, Repr, Rvalue, Statement, Term, Ty};

const F64: Ty = Ty::Float(Format::Binary64);

const MAYBE: Ty = Ty::MaybeNan(Format::Binary64);

const INNER: Ty = Ty::Term(1);

const OUTER: Ty = Ty::Term(2);

/// A function in which `INNER` is `Option<bool>` and `OUTER` is `Option<Option<bool>>`.
fn with_options() -> Code {
    let mut f = Code::new("main", U32);
    let boolean = f.term(Term::Type(Ty::Bool));
    let inner = f.named("Option", &[boolean]);
    f.named("Option", &[inner]);
    f
}

fn link_options(f: Code) -> Program {
    let mut program = link(vec![f]);
    declare_type(&mut program, "Option", over(1, &[]), &[&[], &[Ty::Term(0)]]);
    program
}

/// Stores `Some(None)`, and then reads the variant of the outer or the inner option.
fn nested_variant(ty: Ty) -> Program {
    let mut f = with_options();
    let mut x = f.storage(OUTER);
    let none = f.construct(INNER, 0, &[]);
    let some = f.construct(OUTER, 1, &[none]);
    f.store(x, OUTER, some);

    if ty == INNER {
        x = f.field(x, OUTER, 1, 0);
    }
    let variant = f.bind(U32, Rvalue::VariantAt(at(x, ty)));
    f.returns(variant);
    link_options(f)
}

#[test]
#[unconfined]
fn options_share_a_niche() {
    gives(&nested_variant(OUTER), 1);
    gives(&nested_variant(INNER), 0);
}

/// Takes `Some(Some(true))` through memory, and gives the variant of one variant's field.
fn extracting(variant: u32) -> Program {
    let mut f = with_options();
    let x = f.storage(OUTER);
    let inner = f.construct(INNER, 1, &[constant(Ty::Bool, 1)]);
    let outer = f.construct(OUTER, 1, &[inner]);
    f.store(x, OUTER, outer);

    let loaded = f.load(x, OUTER);
    let field = f.bind(INNER, Rvalue::Extract(loaded, variant, 0));
    let found = f.bind(U32, Rvalue::VariantOf(field));
    f.returns(found);
    link_options(f)
}

#[test]
#[unconfined]
fn only_the_right_variant_has_fields() {
    gives(&extracting(1), 1);
    faults(&extracting(0), Fault::WrongVariant);
}

/// Gives an element of `[7; length]`.
fn repeating(length: u64, index: u32) -> Program {
    let mut f = Code::new("main", U16);
    let ty = f.ty(Term::FixedArray(U16, length));
    let array = f.intrinsic(ty, Intrinsic::Repeat(ty), &[constant(U16, 7)]);
    let found = f.bind(U16, Rvalue::Extract(array, 0, index));
    f.returns(found);
    link(vec![f])
}

#[test]
#[unconfined]
fn a_repeat_takes_no_room() {
    gives(&repeating(1 << 40, u32::MAX), 7);
    gives(&repeating(1, 0), 7);
    faults(&repeating(5, 5), Fault::IndexOutOfRange);
    faults(&repeating(0, 0), Fault::IndexOutOfRange);
}

#[test]
#[unconfined]
fn repeats_go_through_memory() {
    for changed in 0..4 {
        for index in 0..4 {
            let mut f = Code::new("main", U16);
            let ty = f.ty(Term::FixedArray(U16, 4));
            let (x, y) = (f.storage(ty), f.storage(ty));
            let array = f.intrinsic(ty, Intrinsic::Repeat(ty), &[constant(U16, 7)]);
            f.store(x, ty, array);
            let target = f.element(x, ty, changed);
            f.store(target, U16, constant(U16, 8));

            let loaded = f.load(x, ty);
            f.store(y, ty, loaded);
            let source = f.element(y, ty, index);
            let found = f.load(source, U16);
            f.returns(found);
            gives(&link(vec![f]), if index == changed { 8 } else { 7 });
        }
    }
}

#[test]
#[unconfined]
fn types_are_nominal() {
    let mut f = with_options();
    f.bind(OUTER, Rvalue::Construct(INNER, 0, List::new(&[])));
    faults(&link_options(f), Fault::WrongType);

    let mut f = with_options();
    f.construct(INNER, 1, &[constant(U8, 1)]);
    faults(&link_options(f), Fault::WrongType);
}

#[test]
#[unconfined]
fn a_scalar_has_no_fields() {
    let mut f = Code::new("main", U64);
    f.construct(U64, 0, &[]);
    faults(&link(vec![f]), Fault::WrongType);

    let mut f = Code::new("main", U64);
    let x = f.storage(U64);
    f.field(x, U64, 0, 0);
    faults(&link(vec![f]), Fault::WrongType);
}

/// Makes a `NonZeroU8` from this number, directly or through memory.
fn non_zero(number: u64, is_loaded: bool) -> Program {
    let mut f = Code::new("main", Ty::Unit);
    let ty = Ty::Term(f.named("NonZero", &[]));
    let x = f.storage(U8);
    f.store(x, U8, constant(U8, number));
    if is_loaded {
        f.load(x, ty)
    } else {
        f.construct(ty, 0, &[constant(U8, number)])
    };
    f.returns(UNIT);

    let mut repr = Repr::default();
    repr.valid = Some((1, 255));
    let mut program = link(vec![f]);
    declare_with_repr(&mut program, "NonZero", over(0, &[]), &[&[U8]], repr);
    program
}

#[test]
#[unconfined]
fn a_range_limits_values() {
    gives(&non_zero(1, false), 0);
    gives(&non_zero(255, true), 0);
    faults(&non_zero(0, false), Fault::InvalidValue);
    faults(&non_zero(0, true), Fault::InvalidValue);
}

#[test]
#[unconfined]
fn a_variant_takes_just_its_fields() {
    let yes = constant(Ty::Bool, 1);
    for count in [0, 2] {
        let mut f = with_options();
        f.construct(INNER, 1, &vec![yes; count]);
        faults(&link_options(f), Fault::WrongType);
    }
}

#[test]
#[unconfined]
fn an_entry_that_returns_a_struct() {
    let mut f = Code::new("main", Ty::Term(0));
    f.named("Empty", &[]);
    let empty = f.construct(Ty::Term(0), 0, &[]);
    f.returns(empty);

    let mut program = link(vec![f]);
    declare_type(&mut program, "Empty", over(0, &[]), &[&[]]);
    ends(&program, &[Outcome::ReturnedNonScalar]);
}

#[test]
#[unconfined]
fn only_a_declared_local_is_assigned() {
    let mut f = Code::new("main", U32);
    f.push(Statement::Assign(7, Rvalue::Operand(UNIT)));
    faults(&link(vec![f]), Fault::UnknownLocal(7));
}

#[test]
#[unconfined]
fn a_missing_type_is_named() {
    let mut f = with_options();
    f.variable(INNER);
    ends(&link(vec![f]), &[Outcome::Undeclared(id("Option"))]);
}

/// Divides by zero as a `maybe_nan`, stores the result, and loads its bits.
fn stored_quotient(dividend: u64) -> Program {
    let mut f = Code::new("main", U64);
    let x = f.storage(MAYBE);
    let quotient = f.bind(
        MAYBE,
        Rvalue::Binary(DIV, MAYBE, constant(MAYBE, dividend), constant(F64, 0)),
    );
    f.store(x, MAYBE, quotient);
    let bits = f.load(x, U64);
    f.returns(bits);
    link(vec![f])
}

fn returning_float(rvalue: Rvalue<'_>) -> Program {
    let mut f = Code::new("main", F64);
    let float = f.bind(F64, rvalue);
    f.returns(float);
    link(vec![f])
}

#[unconfined]
fn gives_any_nan(program: &Program) {
    let found = outcomes(program, Options::new(), 100);
    assert!(found.len() > 10 && found.contains(&Outcome::Returned(0x7ff8 << 48)));

    for outcome in found {
        let Outcome::Returned(bits) = outcome else {
            panic!("{outcome}")
        };
        assert!(bits % (1 << 63) > 0x7ff0 << 48);
    }
}

#[test]
#[unconfined]
fn only_a_nan_has_its_bits_chosen() {
    let zero = constant(F64, 0);
    gives(&stored_quotient(1), 0x7ff0 << 48);
    gives_any_nan(&stored_quotient(0));
    gives_any_nan(&returning_float(Rvalue::Binary(BinaryOp::Div(Mode::AnyNan), F64, zero, zero)));
    gives_any_nan(&returning_float(Rvalue::ChooseBits(
        Format::Binary64,
        constant(MAYBE, u64::MAX),
    )));
}
