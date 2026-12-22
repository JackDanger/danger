// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An array whose elements are named by known steps from an earlier one leaves memory. It stays
//! there if a step goes past the last element, or backward.

use base::{ItemId, Name};
use interpreter::{Options, Program};
use limits::CompilationConfig;
use mir::Operand::{Constant, Copy};
use mir::{
    BinaryOp, Body, BodyBuf, Entry, Function, FunctionRef, Generics, IntTy, Intrinsic, List, Mode,
    PackedFunction, Place, Projection, Rvalue, Statement, Term, TermBuf, Ty,
};
use mir_library::{Bodies, Defined, Hint, Library, Source};
use mir_optimizer::Budget;
use pool::Pool;
use rewritten::optimize;

const BYTE: Ty = Ty::Int(IntTy::U8);

const HALF: Ty = Ty::Int(IntTy::U16);

const ROW: Ty = Ty::Term(0);

const ROWS: Ty = Ty::Term(1);

const MAIN: u64 = 1;

const STEP: u64 = 2;

fn main() {
    let pool = Pool::new(1);
    for more in [0, 1, 2] {
        let crates = vec![Bodies::new(vec![stepping(more)], Vec::new(), Vec::new())];
        let library = Library::new(&crates, CompilationConfig::default());
        let main = ItemId::from_bits(MAIN);
        let optimized = optimize(main, &crates[0], &library, Budget::large(), &pool);
        report(more, &optimized);
    }
    for more in [1, u64::MAX] {
        let functions = vec![calling(more), wrapping_step()];
        let crates = vec![Bodies::new(functions, Vec::new(), Vec::new())];
        let library = Library::new(&crates, CompilationConfig::default());
        let main = ItemId::from_bits(MAIN);
        let optimized = optimize(main, &crates[0], &library, Budget::large(), &pool);
        report(more, &optimized);
    }
}

fn report(more: u64, bodies: &Bodies) {
    let mut program = Program::new(CompilationConfig::default());
    let own = &bodies.functions()[0];
    let function = &own.source.as_ref().expect("it has a body").function;
    program.add_function(own.id, own.name.as_str(), function.clone());

    let stores = count_stores(function.get().body);
    let run = program.run(own.id, &[7], &Options::new());
    println!("{more} more: {stores} stored in memory, {run}");
}

fn count_stores(body: Body<'_>) -> u32 {
    let mut stores = 0;
    for statement in body {
        match statement {
            Statement::WithStorage(_, _, inner) => stores += count_stores(inner),
            Statement::Store(..) => stores += 1,
            _ => {}
        }
    }
    stores
}

/// Fills a `[[u8; 3]; 2]`, stores its argument some elements past the second of the first row, and
/// returns the third.
fn stepping(more: u64) -> Defined {
    let mut terms = TermBuf::new();
    terms.push(&Term::FixedArray(BYTE, 3));
    terms.push(&Term::FixedArray(ROW, 2));

    let (argument, pointer, row, rows, third) = (0, 1, 2, 3, 4);
    let bytes = [Constant(BYTE, 1), Constant(BYTE, 2), Constant(BYTE, 3)];
    let both = [Copy(row), Copy(row)];
    let (first, second) = (Projection::Field(0, 0), Projection::Field(0, 1));
    let step = Projection::Further(Constant(Ty::Usize, 1));
    let written = [
        first,
        second,
        Projection::Further(Constant(Ty::Usize, more)),
    ];
    let read = [first, first, step, step];

    let mut inner = BodyBuf::new();
    inner.push(&Statement::Assign(row, Rvalue::Construct(ROW, 0, List::new(&bytes))));
    inner.push(&Statement::Assign(rows, Rvalue::Construct(ROWS, 0, List::new(&both))));
    inner.push(&Statement::Store(at(pointer, &[]), Copy(rows)));
    inner.push(&Statement::Store(at(pointer, &written), Copy(argument)));
    inner.push(&Statement::Assign(third, Rvalue::Load(at(pointer, &read))));
    inner.push(&Statement::Return(Copy(third)));
    let mut body = BodyBuf::new();
    body.push(&Statement::WithStorage(pointer, ROWS, inner.as_body()));

    let function = PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[BYTE]),
        result: BYTE,
        variables: List::new(&[Ty::NonNull, ROW, ROWS, BYTE]),
        entry: Entry::Start,
        body: body.as_body(),
    });
    Defined {
        id: ItemId::from_bits(MAIN),
        name: Name::new("main"),
        header: None,
        source: Some(Source::new(function, Hint::INLINE)),
    }
}

/// Fills a `[u16; 3]`, stores its argument where `wrapping_step` leads from the second element,
/// and returns the third.
fn calling(more: u64) -> Defined {
    let mut terms = TermBuf::new();
    terms.push(&Term::FixedArray(HALF, 3));

    let (argument, pointer, row, second, next, third) = (0, 1, 2, 3, 4, 5);
    let bytes = [Constant(HALF, 1), Constant(HALF, 2), Constant(HALF, 3)];
    let steps = [Projection::Field(0, 1), Projection::Field(0, 2)];
    let behind = |pointer, ty, steps| Place {
        pointer: Copy(pointer),
        ty,
        projections: List::new(steps),
    };

    let mut inner = BodyBuf::new();
    inner.push(&Statement::Assign(row, Rvalue::Construct(ROW, 0, List::new(&bytes))));
    inner.push(&Statement::Store(behind(pointer, ROW, &[]), Copy(row)));
    inner.push(&Statement::Assign(second, Rvalue::AddressOf(behind(pointer, ROW, &steps[..1]))));
    inner.push(&Statement::Call(
        next,
        FunctionRef::Function(ItemId::from_bits(STEP), List::empty()),
        List::new(&[Copy(second), Constant(Ty::Usize, more)]),
    ));
    inner.push(&Statement::Store(behind(next, HALF, &[]), Copy(argument)));
    inner.push(&Statement::Assign(third, Rvalue::Load(behind(pointer, ROW, &steps[1..]))));
    inner.push(&Statement::Return(Copy(third)));
    let mut body = BodyBuf::new();
    body.push(&Statement::WithStorage(pointer, ROW, inner.as_body()));

    let function = PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[HALF]),
        result: HALF,
        variables: List::new(&[Ty::NonNull, ROW, Ty::RawPointer, Ty::RawPointer, HALF]),
        entry: Entry::Start,
        body: body.as_body(),
    });
    Defined {
        id: ItemId::from_bits(MAIN),
        name: Name::new("main"),
        header: None,
        source: Some(Source::new(function, Hint::INLINE)),
    }
}

/// Moves a pointer to `u16`s by a product and a sum that wrap.
fn wrapping_step() -> Defined {
    let (pointer, count, address, size, bytes, sum, next) = (0, 1, 2, 3, 4, 5, 6);
    let (times, plus) = (BinaryOp::Mul(Mode::Wrapping), BinaryOp::Add(Mode::Wrapping));
    let mut body = BodyBuf::new();
    body.push(&Statement::Assign(
        address,
        Rvalue::Intrinsic(Intrinsic::Addr, List::new(&[Copy(pointer)])),
    ));
    body.push(&Statement::Assign(size, Rvalue::SizeOf(HALF)));
    body.push(&Statement::Assign(
        bytes,
        Rvalue::Binary(times, Ty::Usize, Copy(count), Copy(size)),
    ));
    body.push(&Statement::Assign(
        sum,
        Rvalue::Binary(plus, Ty::Usize, Copy(address), Copy(bytes)),
    ));
    body.push(&Statement::Assign(
        next,
        Rvalue::Intrinsic(Intrinsic::WithAddr, List::new(&[Copy(pointer), Copy(sum)])),
    ));
    body.push(&Statement::Return(Copy(next)));

    let function = PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: TermBuf::new().as_list(),
        },
        parameters: List::new(&[Ty::RawPointer, Ty::Usize]),
        result: Ty::RawPointer,
        variables: List::new(&[Ty::Usize, Ty::Usize, Ty::Usize, Ty::Usize, Ty::RawPointer]),
        entry: Entry::Start,
        body: body.as_body(),
    });
    Defined {
        id: ItemId::from_bits(STEP),
        name: Name::new("step"),
        header: None,
        source: Some(Source::new(function, Hint::INLINE)),
    }
}

fn at(pointer: u32, steps: &[Projection]) -> Place<'_> {
    Place {
        pointer: Copy(pointer),
        ty: ROWS,
        projections: List::new(steps),
    }
}
