// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An enum that is loaded and stored whole is split only if it is used apart more often, since each
//! whole move of a split enum is a switch.


use base::{ItemId, Name};
use limits::CompilationConfig;
use mir::Operand::Copy;
use mir::{
    Body, BodyBuf, Declaration, Entry, Function, Generics, IntTy, List, PackedDeclaration,
    PackedFunction, Place, Preorder, Repr, Rvalue, Statement, Term, TermBuf, Ty, TypeDefinition,
    UnaryOp, VariantBuf,
};
use mir_library::{Bodies, Declared, Defined, Hint, Library, Source};
use mir_optimizer::Budget;
use pool::Pool;
use rewritten::optimize;

const WORD: Ty = Ty::Int(IntTy::U32);

const CHOICE: u64 = 1;

const MAIN: u64 = 2;

fn main() {
    for (name, reads_fields) in [("no field read", false), ("a field read twice", true)] {
        let (switches, _) = counts(passing(reads_fields));
        println!("{name}: {switches} switches");
    }
    println!("built here, stored twice: {} switches", counts(sending()).0);
    for returns in [0, 2] {
        let (_, extracts) = counts(turning(returns));
        println!("a loop with {returns} returns: {extracts} fields extracted in it");
    }
}

/// The switches of the optimized function, and the extractions in its loops.
fn counts(function: Defined) -> (u32, u32) {
    let crates = vec![Bodies::new(vec![function], vec![choice()], Vec::new())];
    let library = Library::new(&crates, CompilationConfig::default());
    let (main, pool) = (ItemId::from_bits(MAIN), Pool::new(1));
    let optimized = optimize(main, &crates[0], &library, Budget::large(), &pool);
    let source = optimized.functions()[0].source.as_ref();
    let function = &source.expect("it has a body").function;

    let (mut switches, mut extracts) = (0, 0);
    let mut walk = Preorder::new(function.get().body, false);
    while let Some(statement) = &walk.next_untagged() {
        let is_in_loop = walk.tag();
        let is_extract = matches!(statement, Statement::Assign(_, Rvalue::Extract(..)));
        switches += matches!(statement, Statement::Switch(..)) as u32;
        extracts += (is_in_loop && is_extract) as u32;
        let is_loop = matches!(statement, Statement::Loop(_));
        walk.enter(statement, is_in_loop || is_loop);
    }
    (switches, extracts)
}

/// `enum Choice { A(u32), B(u32), C(u32), Neither }`
fn choice() -> Declared {
    let mut variants = VariantBuf::new();
    for fields in [&[WORD][..], &[WORD][..], &[WORD][..], &[][..]] {
        variants.push(&List::new(fields));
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

/// Loads a value, may replace it, stores it elsewhere, and returns its variant or a field.
fn passing(reads_fields: bool) -> Defined {
    let (from, to, replaces, value, result) = (0, 1, 2, 4, 5);

    let mut replacing = BodyBuf::new();
    let neither = Rvalue::Construct(Ty::Term(0), 3, List::empty());
    replacing.push(&Statement::Assign(value, neither));

    let mut body = BodyBuf::new();
    body.push(&Statement::Assign(value, Rvalue::Load(at(from))));
    body.push(&Statement::Cond(
        Copy(replaces),
        replacing.as_body(),
        Body::empty(),
    ));
    body.push(&Statement::Store(at(to), Copy(value)));
    body.push(&Statement::Assign(result, Rvalue::VariantOf(Copy(value))));
    if reads_fields {
        let field = Rvalue::Extract(Copy(value), 0, 0);
        body.push(&Statement::Assign(result, field));
        body.push(&Statement::Store(word_at(from), Copy(result)));
        let again = Rvalue::Extract(Copy(value), 0, 0);
        body.push(&Statement::Assign(result, again));
    }
    body.push(&Statement::Return(Copy(result)));
    define(&body)
}

/// Builds one of two values, stores it in two places, and returns its variant.
fn sending() -> Defined {
    let (from, to, replaces, value, result) = (0, 1, 2, 4, 5);
    let fields = [Copy(result)];
    let mut replacing = BodyBuf::new();
    let second = Rvalue::Construct(Ty::Term(0), 1, List::new(&fields));
    replacing.push(&Statement::Assign(value, second));

    let mut body = BodyBuf::new();
    body.push(&Statement::Assign(result, Rvalue::Load(word_at(from))));
    let first = Rvalue::Construct(Ty::Term(0), 0, List::new(&fields));
    body.push(&Statement::Assign(value, first));
    let choice = Statement::Cond(Copy(replaces), replacing.as_body(), Body::empty());
    body.push(&choice);
    body.push(&Statement::Store(at(to), Copy(value)));
    body.push(&Statement::Store(at(from), Copy(value)));
    body.push(&Statement::Assign(result, Rvalue::VariantOf(Copy(value))));
    body.push(&Statement::Return(Copy(result)));
    define(&body)
}

/// Loads a value, builds it anew from its field in a loop, and stores it at each way out.
fn turning(returns: u32) -> Defined {
    let (from, to, stops, leaves, value, result) = (0, 1, 2, 3, 4, 5);
    let mut ending = BodyBuf::new();
    ending.push(&Statement::Store(at(to), Copy(value)));
    ending.push(&Statement::Return(Copy(result)));
    let mut stopping = BodyBuf::new();
    stopping.push(&Statement::Exit(1));

    let mut turn = BodyBuf::new();
    let field = Rvalue::Extract(Copy(value), 0, 0);
    turn.push(&Statement::Assign(result, field));
    let flipped = Rvalue::Unary(UnaryOp::Not, WORD, Copy(result));
    turn.push(&Statement::Assign(result, flipped));
    let fields = [Copy(result)];
    let built = Rvalue::Construct(Ty::Term(0), 0, List::new(&fields));
    turn.push(&Statement::Assign(value, built));
    for _ in 0..returns {
        let leaving = Statement::Cond(Copy(leaves), ending.as_body(), Body::empty());
        turn.push(&leaving);
        turn.push(&Statement::Assign(leaves, Rvalue::Load(flag_at(from))));
    }
    turn.push(&Statement::Assign(stops, Rvalue::Load(flag_at(to))));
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

fn flag_at(pointer: u32) -> Place<'static> {
    Place {
        ty: Ty::Bool,
        ..at(pointer)
    }
}

fn word_at(pointer: u32) -> Place<'static> {
    Place {
        ty: WORD,
        ..at(pointer)
    }
}
