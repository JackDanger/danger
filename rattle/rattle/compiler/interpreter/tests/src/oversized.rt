// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Types and values that grow exponentially. Each run has to end soon.
//!
//! ```text
//! struct Pair<T>(T, T);
//! enum Maybe<T> { No, Yes(T) }
//! enum Never {}
//! ```

use crate::build::*;
use interpreter::{Fault, Options, Outcome, Program};
use limits::Limit;
use mir::GenericArg::Known;
use mir::{AbortKind, Intrinsic, List, Rvalue, Statement, Term, Ty, VectorOp};

const T: Ty = Ty::Term(0);

fn linked(functions: Vec<Code>) -> Program {
    let mut program = link(functions);
    declare_type(&mut program, "Pair", over(1, &[]), &[&[T, T]]);
    declare_type(&mut program, "Maybe", over(1, &[]), &[&[], &[T]]);
    declare_type(&mut program, "Never", over(0, &[]), &[]);
    program
}

fn with_little_room() -> Options {
    let mut options = Options::new();
    options.limits.max_interpreted_elements = 1000;
    options
}

#[unconfined]
fn ends_once(program: &Program, options: Options, expected: Outcome) {
    assert!(outcomes(program, options, 1) == vec![expected]);
}

/// The pair goes through memory and loses a level on its way.
///
/// ```text
/// fn double<T: Copy>(value: T, n: u64) -> u64 {
///     if n == 0 { return 1; }
///     let stored = Pair(Pair(value, value), Pair(value, value));
///     double((*&stored).1, n - 1)
/// }
/// ```
fn doubling(seed: Ty, times: u64) -> Program {
    let mut f = Code::generic("double", 1, U64);
    let pair = f.named("Pair", &[0]);
    let pairs = Ty::Term(f.named("Pair", &[pair]));
    let (value, n) = (f.parameter(T), f.parameter(U64));
    f.begin(Scope::IfEqual(n, 0));
    f.returns(long(1));
    f.end();
    let two = f.construct(Ty::Term(pair), 0, &[value, value]);
    let four = f.construct(pairs, 0, &[two, two]);
    let stored = f.storage(pairs);
    f.store(stored, pairs, four);
    let loaded = f.load(stored, pairs);
    let second = f.bind(Ty::Term(pair), Rvalue::Extract(loaded, 0, 1));
    let fewer = f.binary(SUB, n, long(1));
    let result = f.call(U64, function("double", &[Known(pair)]), &[second, fewer]);
    f.returns(result);

    let mut main = Code::new("main", U64);
    let first = main.term(Term::Type(seed));
    let result = main.call(
        U64,
        function("double", &[Known(first)]),
        &[constant(seed, 0), long(times)],
    );
    main.returns(result);
    linked(vec![main, f])
}

#[test]
#[unconfined]
fn a_value_of_no_size_takes_no_room() {
    ends_once(
        &doubling(Ty::Unit, 100),
        Options::new(),
        Outcome::Returned(1),
    );
    ends_once(
        &doubling(Ty::Unit, 1000),
        Options::new(),
        Outcome::Aborted(AbortKind::TypeOverflow),
    );
}

#[test]
#[unconfined]
fn a_value_may_have_too_many_parts() {
    ends_once(&doubling(U8, 5), with_little_room(), Outcome::Returned(1));
    ends_once(
        &doubling(U8, 1000),
        with_little_room(),
        Outcome::NoRoomForArray,
    );
}

/// Loads `Pair`s of `leaf`, nested this deeply, from a new page.
fn loading(leaf: Term<'_>, depth: u32) -> Program {
    let mut f = Code::new("main", U64);
    let mut nested = f.term(leaf);
    for _ in 0..depth {
        nested = f.named("Pair", &[nested]);
    }
    let page = f.map_pages(4096);
    f.load(page, Ty::Term(nested));
    f.returns(long(1));
    linked(vec![f])
}

#[test]
#[unconfined]
fn a_load_may_have_too_many_parts() {
    ends_once(
        &loading(Term::Type(U8), 8),
        with_little_room(),
        Outcome::Returned(1),
    );
    ends_once(
        &loading(Term::Type(U8), 9),
        with_little_room(),
        Outcome::NoRoomForArray,
    );
}

#[test]
#[unconfined]
fn omitted_fields_still_need_values() {
    faults(
        &loading(Term::Named(id("Never"), List::new(&[])), 100),
        Fault::InvalidValue,
    );
}

#[test]
fn a_computed_value_is_written_out() {
    for mut program in [doubling(Ty::Unit, 100), loading(Term::Type(Ty::Unit), 100)] {
        let computed = program.compute(id("main"), id("VALUE"), false, &with_little_room());
        assert!(computed.value.err() == Some(Outcome::Reached(Limit::InterpretedElements)));
    }
}

/// A pointer to `unit::<T>`, where `T` has the type below it twice at each level.
#[test]
fn a_computed_value_names_each_type_once() {
    let mut f = Code::new("main", Ty::NonNull);
    let mut nested = f.term(Term::Type(U8));
    for _ in 0..100 {
        nested = f.named("Both", &[nested, nested]);
    }
    let target = [Known(nested)];
    let pointer = f.bind(
        Ty::NonNull,
        Rvalue::FunctionPointer(function("unit", &target)),
    );
    f.returns(pointer);

    let mut program = linked(vec![f]);
    let computed = program.compute(id("main"), id("VALUE"), false, &Options::new());
    assert!(computed.value.is_ok());
}

/// `transmute::<Maybe<[u8; 1 << 40]>, MaybeUninit<_>>(Maybe::No)`
#[test]
#[unconfined]
fn bytes_may_not_fit_in_a_block() {
    let mut f = Code::new("main", U64);
    let array = f.term(Term::FixedArray(U8, 1 << 40));
    let maybe = Ty::Term(f.named("Maybe", &[array]));
    let bytes = f.ty(Term::MaybeUninit(maybe));
    let no = f.construct(maybe, 0, &[]);
    f.intrinsic(bytes, Intrinsic::Transmute(maybe, bytes), &[no]);
    f.returns(long(1));
    ends_once(&linked(vec![f]), Options::new(), Outcome::NoRoomForArray);
}

#[test]
#[unconfined]
fn a_vector_may_have_too_many_lanes() {
    for is_from_array in [false, true] {
        let mut f = Code::new("main", U64);
        let (array, lanes) = (
            f.ty(Term::FixedArray(U32, 1 << 31)),
            f.ty(Term::FixedSimd(U32, 1 << 31)),
        );
        let zeros = f.intrinsic(array, Intrinsic::Repeat(array), &[constant(U32, 0)]);
        let op = if is_from_array {
            VectorOp::FromArray(zeros)
        } else {
            VectorOp::LaneIndices
        };
        let vector = f.variable(lanes);
        f.push(Statement::Vector(local(vector), op));
        f.returns(long(1));
        ends_once(&linked(vec![f]), Options::new(), Outcome::NoRoomForArray);
    }
}

/// `struct Level0<T>(T);` and `struct Level1<T>(Level0<Pair<T>>, Level0<Maybe<T>>);` and so on.
#[test]
#[unconfined]
fn a_type_may_hold_too_many_others() {
    let mut f = Code::new("main", U64);
    let unit = f.term(Term::Type(Ty::Unit));
    let top = Ty::Term(f.named("Level20", &[unit]));
    let size = f.bind(U64, Rvalue::SizeOf(top));
    f.returns(size);

    let mut program = linked(vec![f]);
    declare_type(&mut program, "Level0", over(1, &[]), &[&[T]]);
    for level in 0..20 {
        let below = id(&format!("Level{level}"));
        let terms = [
            Term::Named(id("Pair"), List::new(&[0])),
            Term::Named(id("Maybe"), List::new(&[0])),
            Term::Named(below, List::new(&[1])),
            Term::Named(below, List::new(&[2])),
        ];
        declare_type(
            &mut program,
            &format!("Level{}", level + 1),
            over(1, &terms),
            &[&[Ty::Term(3), Ty::Term(4)]],
        );
    }
    ends_once(&program, Options::new(), Outcome::TooComplex);
}
