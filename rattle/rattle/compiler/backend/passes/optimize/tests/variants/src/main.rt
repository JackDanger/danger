// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An enum with many fields stays whole where it moves whole, however often it is read apart.

use base::{ItemId, Name};
use limits::CompilationConfig;
use mir::Operand::Copy;
use mir::{
    Body, BodyBuf, Declaration, Entry, Function, Generics, IntTy, List, PackedDeclaration,
    PackedFunction, Place, Preorder, Repr, Rvalue, Statement, Term, TermBuf, Ty, TypeDefinition,
    VariantBuf,
};
use mir_library::{Bodies, Declared, Defined, Hint, Library, Source};
use mir_optimizer::Budget;
use pool::Pool;
use rewritten::optimize;

const WORD: Ty = Ty::Int(IntTy::U32);

const CHOICE: u64 = 1;

const MAIN: u64 = 2;

fn main() {
    for payloads in [4, 5] {
        let count = switches(passing(), payloads);
        println!("{payloads} payloads: {count} switches");
    }
    for payloads in [5, 12, 13] {
        let count = switches(stepping(), payloads);
        println!("{payloads} payloads, tested in a loop: {count} switches");
    }
    let is_built = |it: &Statement<'_>| matches!(it, Statement::Assign(_, Rvalue::Construct(..)));
    let built = count(staying(), 13, is_built);
    println!("13 payloads, never moved: {built} built whole");
}

fn switches(function: Defined, payloads: u32) -> u32 {
    count(function, payloads, |it| matches!(it, Statement::Switch(..)))
}

fn count(function: Defined, payloads: u32, counts: impl Fn(&Statement<'_>) -> bool + Drop) -> u32 {
    let crates = vec![Bodies::new(
        vec![function],
        vec![choice(payloads)],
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
        count += counts(statement) as u32;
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

/// Loads a value, may replace it, stores it elsewhere, and reads a field twice.
fn passing() -> Defined {
    let (from, to, replaces, value, result) = (0, 1, 2, 4, 5);

    let mut replacing = BodyBuf::new();
    let neither = Rvalue::Construct(Ty::Term(0), 0, List::empty());
    replacing.push(&Statement::Assign(value, neither));

    let mut body = BodyBuf::new();
    body.push(&Statement::Assign(value, Rvalue::Load(at(from))));
    let choice = Statement::Cond(Copy(replaces), replacing.as_body(), Body::empty());
    body.push(&choice);
    body.push(&Statement::Store(at(to), Copy(value)));
    body.push(&Statement::Assign(result, Rvalue::VariantOf(Copy(value))));
    let field = Rvalue::Extract(Copy(value), 1, 0);
    body.push(&Statement::Assign(result, field));
    body.push(&Statement::Store(word_at(from), Copy(result)));
    let again = Rvalue::Extract(Copy(value), 1, 0);
    body.push(&Statement::Assign(result, again));
    body.push(&Statement::Return(Copy(result)));
    define(&body)
}

/// Loads a value, tests and builds it in a loop, and stores it after.
fn stepping() -> Defined {
    let (from, to, stops, value, result) = (0, 1, 2, 4, 5);
    let mut stopping = BodyBuf::new();
    stopping.push(&Statement::Exit(1));

    let mut turn = BodyBuf::new();
    turn.push(&Statement::Assign(result, Rvalue::VariantOf(Copy(value))));
    turn.push(&Statement::Store(word_at(from), Copy(result)));
    let fields = [Copy(result)];
    let built = Rvalue::Construct(Ty::Term(0), 1, List::new(&fields));
    turn.push(&Statement::Assign(value, built));
    let flag = Place {
        ty: Ty::Bool,
        ..at(to)
    };
    turn.push(&Statement::Assign(stops, Rvalue::Load(flag)));
    let stop = Statement::Cond(Copy(stops), stopping.as_body(), Body::empty());
    turn.push(&stop);

    let mut turns = BodyBuf::new();
    turns.push(&Statement::Loop(turn.as_body()));
    let mut body = BodyBuf::new();
    body.push(&Statement::Assign(value, Rvalue::Load(at(from))));
    body.push(&Statement::Block(turns.as_body()));
    body.push(&Statement::Store(at(to), Copy(value)));
    body.push(&Statement::Return(Copy(result)));
    define(&body)
}

/// Builds one of two values, and returns its variant after a store.
fn staying() -> Defined {
    let (from, replaces, value, result) = (0, 2, 4, 5);
    let fields = [Copy(result)];
    let mut replacing = BodyBuf::new();
    let second = Rvalue::Construct(Ty::Term(0), 2, List::new(&fields));
    replacing.push(&Statement::Assign(value, second));

    let mut body = BodyBuf::new();
    body.push(&Statement::Assign(result, Rvalue::Load(word_at(from))));
    let first = Rvalue::Construct(Ty::Term(0), 1, List::new(&fields));
    body.push(&Statement::Assign(value, first));
    let choice = Statement::Cond(Copy(replaces), replacing.as_body(), Body::empty());
    body.push(&choice);
    body.push(&Statement::Store(word_at(from), Copy(result)));
    body.push(&Statement::Assign(result, Rvalue::VariantOf(Copy(value))));
    body.push(&Statement::Return(Copy(result)));
    define(&body)
}

/// It takes two pointers and two flags, and has a `Choice` and a word.
fn define(body: &BodyBuf) -> Defined {
    let mut terms = TermBuf::new();
    terms.push(&Term::Named(ItemId::from_bits(CHOICE), List::empty()));
    let function = PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[Ty::NonNull, Ty::NonNull, Ty::Bool, Ty::Bool]),
        result: WORD,
        variables: List::new(&[Ty::Term(0), WORD]),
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

fn at(pointer: u32) -> Place<'static> {
    Place {
        pointer: Copy(pointer),
        ty: Ty::Term(0),
        projections: List::empty(),
    }
}

fn word_at(pointer: u32) -> Place<'static> {
    Place {
        ty: WORD,
        ..at(pointer)
    }
}
