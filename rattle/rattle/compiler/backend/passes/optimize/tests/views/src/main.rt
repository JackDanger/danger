// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A variable of a large enum leaves memory if the body only reads inside it, after a test.

mod moved;

use base::{ItemId, Name};
use limits::CompilationConfig;
use mir::Operand::{Constant, Copy};
use mir::{
    ArmBuf, BinaryOp, Body, BodyBuf, Declaration, Entry, Function, Generics, IntTy, List, Mode,
    PackedDeclaration, PackedFunction, Place, Preorder, Projection, Repr, Rvalue, Statement, Term,
    TermBuf, Ty, TypeDefinition, VariantBuf,
};
use mir_library::{Bodies, Declared, Defined, Hint, Library, Source};
use mir_optimizer::Budget;
use moved::Repeats;
use pool::Pool;
use rewritten::optimize;

const WORD: Ty = Ty::Int(IntTy::U32);

const CHOICE: u64 = 1;

const MAIN: u64 = 2;

const CURSOR: u64 = 3;

const PAYLOADS: u32 = 40;

fn main() {
    for (name, tested, writes) in [
        ("read after a test", 1, false),
        ("read after a test of another variant", 2, false),
        ("written after a test", 1, true),
    ] {
        println!("{name}: {} accesses", accesses(matching(tested, writes)));
    }
    println!("a count beside an array: {} accesses", accesses(counting()));
    for (name, copies, repeats) in [
        ("moved whole 1 times", 0, Repeats::Nothing),
        ("moved whole 16 times", 15, Repeats::Nothing),
        ("written in a loop", 5, Repeats::Writes),
        ("written and moved in a loop", 5, Repeats::Both),
    ] {
        let left = accesses(moved::moving(copies, repeats));
        println!("{name}: {left} accesses");
    }
}

/// The loads, stores and reads of a variant that are left.
fn accesses(function: Defined) -> u32 {
    let crates = vec![Bodies::new(
        vec![function],
        vec![choice(PAYLOADS), cursor(), moved::row(), moved::grid()],
        Vec::new()
    )];
    let library = Library::new(&crates, CompilationConfig::default());
    let (main, pool) = (ItemId::from_bits(MAIN), Pool::new(1));
    let optimized = optimize(main, &crates[0], &library, Budget::large(), &pool);
    let source = optimized.functions()[0].source.as_ref();
    let function = &source.expect("it has a body").function;

    let mut count = 0;
    let mut walk = Preorder::new(function.get().body, ());
    while let Some(statement) = &walk.next_untagged() {
        count += matches!(
            statement,
            Statement::Store(..) | Statement::Assign(_, Rvalue::Load(_) | Rvalue::VariantAt(_))
        ) as u32;
        walk.enter(statement, ());
    }
    count
}

/// A variant without fields, and then so many with a word each.
fn choice(payloads: u32) -> Declared {
    let mut variants = VariantBuf::new();
    variants.push(&List::empty());
    for _ in 0..payloads {
        variants.push(&List::new(&[WORD]));
    }
    let declaration = PackedDeclaration::new(&Declaration::Type(TypeDefinition {
        generics: Generics {
            parameter_count: 0,
            terms: List::empty(),
        },
        variants: variants.as_list(),
        repr: Repr::default(),
        hides_niche: false,
    }));
    Declared {
        id: ItemId::from_bits(CHOICE),
        name: Name::new("Choice"),
        declaration,
    }
}

/// Stores its parameter, tests for a variant, and reads the field of variant 1.
fn matching(tested: u128, writes: bool) -> Defined {
    let (value, pointer, tag, result) = (0, 1, 2, 3);
    let steps = [Projection::Field(1, 0)];
    let at = |depth: usize| Place {
        pointer: Copy(pointer),
        ty: Ty::Term(0),
        projections: List::new(&steps[..depth]),
    };

    let mut found = BodyBuf::new();
    if writes {
        found.push(&Statement::Store(at(1), Copy(tag)));
    }
    found.push(&Statement::Assign(result, Rvalue::Load(at(1))));
    found.push(&Statement::Return(Copy(result)));
    let mut arms = ArmBuf::new();
    arms.push_arm(List::new(&[tested]), &mut found);
    let mut other = BodyBuf::new();
    other.push(&Statement::Return(Constant(WORD, 0)));

    let mut inner = BodyBuf::new();
    inner.push(&Statement::Store(at(0), Copy(value)));
    inner.push(&Statement::Assign(tag, Rvalue::VariantAt(at(0))));
    inner.push_switch(Copy(tag), &mut arms, &mut other);
    let mut body = BodyBuf::new();
    body.push(&Statement::WithStorage(pointer, Ty::Term(0), inner.as_body()));
    body.push(&Statement::Unreachable);

    let mut terms = TermBuf::new();
    terms.push(&Term::Named(ItemId::from_bits(CHOICE), List::empty()));
    let function = PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[Ty::Term(0)]),
        result: WORD,
        variables: List::new(&[Ty::NonNull, WORD, WORD]),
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

/// A count and an array of words.
fn cursor() -> Declared {
    let (mut variants, mut terms) = (VariantBuf::new(), TermBuf::new());
    terms.push(&Term::FixedArray(WORD, 100));
    variants.push(&List::new(&[Ty::Usize, Ty::Term(0)]));
    let declaration = PackedDeclaration::new(&Declaration::Type(TypeDefinition {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        variants: variants.as_list(),
        repr: Repr::default(),
        hides_niche: false,
    }));
    Declared {
        id: ItemId::from_bits(CURSOR),
        name: Name::new("Cursor"),
        declaration,
    }
}

/// Stores its parameter, and counts on to the first word that is 0.
fn counting() -> Defined {
    let (value, pointer, count, word, is_zero) = (0, 1, 2, 3, 4);
    let first = [Projection::Field(0, 0)];
    let element = [Projection::Field(0, 1), Projection::Element(Copy(count))];
    let at = |steps| Place {
        pointer: Copy(pointer),
        ty: Ty::Term(0),
        projections: List::new(steps),
    };

    let (mut turn, mut found) = (BodyBuf::new(), BodyBuf::new());
    found.push(&Statement::Return(Copy(word)));
    turn.push(&Statement::Assign(count, Rvalue::Load(at(&first))));
    turn.push(&Statement::Assign(word, Rvalue::Load(at(&element))));
    let test = Rvalue::Binary(BinaryOp::Eq, WORD, Copy(word), Constant(WORD, 0));
    turn.push(&Statement::Assign(is_zero, test));
    let leave = Statement::Cond(Copy(is_zero), found.as_body(), Body::empty());
    turn.push(&leave);
    let (add, one) = (BinaryOp::Add(Mode::Wrapping), Constant(Ty::Usize, 1));
    let next = Rvalue::Binary(add, Ty::Usize, Copy(count), one);
    turn.push(&Statement::Assign(count, next));
    turn.push(&Statement::Store(at(&first), Copy(count)));

    let (mut inner, mut body) = (BodyBuf::new(), BodyBuf::new());
    inner.push(&Statement::Store(at(&[]), Copy(value)));
    inner.push(&Statement::Loop(turn.as_body()));
    body.push_storage(pointer, Ty::Term(0), &mut inner);
    body.push(&Statement::Unreachable);

    let mut terms = TermBuf::new();
    terms.push(&Term::Named(ItemId::from_bits(CURSOR), List::empty()));
    let function = PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[Ty::Term(0)]),
        result: WORD,
        variables: List::new(&[Ty::NonNull, Ty::Usize, WORD, Ty::Bool]),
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
