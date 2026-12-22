// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A variable whose field is lent on one way out of a block, to short code after it, leaves memory.

use base::{ItemId, Name};
use limits::CompilationConfig;
use mir::Operand::{Constant, Copy};
use mir::{
    BodyBuf, Declaration, Entry, Function, Generics, IntTy, List, PackedDeclaration,
    PackedFunction, Place, Preorder, Projection, Repr, Rvalue, Statement, Term, TermBuf, Ty,
    TypeDefinition, VariantBuf,
};
use mir_library::{Bodies, Declared, Defined, Hint, Library, Source};
use mir_optimizer::Budget;
use pool::Pool;
use rewritten::optimize;

const WORD: Ty = Ty::Int(IntTy::U32);

const PAIR: u64 = 1;

const MAIN: u64 = 2;

fn main() {
    println!("{} loads and stores", counts(lending()).0);
    println!("a chain of loans stays short: {}", counts(chain(18)).1 < 2000);
}

/// The loads and stores, and all statements.
fn counts(function: Defined) -> (u32, u32) {
    let crates = vec![Bodies::new(vec![function], vec![pair()], Vec::new())];
    let library = Library::new(&crates, CompilationConfig::default());
    let (main, pool) = (ItemId::from_bits(MAIN), Pool::new(1));
    let optimized = optimize(main, &crates[0], &library, Budget::large(), &pool);
    let source = optimized.functions()[0].source.as_ref();
    let function = &source.expect("it has a body").function;

    let (mut count, mut all) = (0, 0);
    let mut walk = Preorder::new(function.get().body, ());
    while let Some(statement) = &walk.next_untagged() {
        let is_load = matches!(statement, Statement::Assign(_, Rvalue::Load(_)));
        count += (is_load || matches!(statement, Statement::Store(..))) as u32;
        all += 1;
        walk.enter(statement, ());
    }
    (count, all)
}

/// `struct Pair(u32, u32)`
fn pair() -> Declared {
    let mut variants = VariantBuf::new();
    variants.push(&List::new(&[WORD, WORD]));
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
        id: ItemId::from_bits(PAIR),
        name: Name::new("Pair"),
        declaration,
    }
}

/// Lends a field of a variable if the flag is set, and reads it in the scope of another.
fn lending() -> Defined {
    let (word, lends, variable, lent, is_lent, other, result) = (0, 1, 2, 3, 4, 5, 6);
    let (both, second) = (7, [Projection::Field(0, 1)]);
    let whole = || Place {
        ty: Ty::Term(0),
        ..at(variable)
    };
    let field = Place {
        projections: List::new(&second),
        ..whole()
    };
    let set = |local, ty, bits| Statement::Assign(local, Rvalue::Operand(Constant(ty, bits)));

    let mut lending = BodyBuf::new();
    lending.push(&Statement::Assign(lent, Rvalue::AddressOf(field)));
    lending.push(&set(is_lent, Ty::Bool, 1));
    lending.push(&Statement::Exit(0));
    let mut choice = BodyBuf::new();
    let mut nothing = BodyBuf::new();
    choice.push_cond(Copy(lends), &mut lending, &mut nothing);
    choice.push(&set(is_lent, Ty::Bool, 0));

    let (mut reading, mut zero) = (BodyBuf::new(), BodyBuf::new());
    reading.push(&Statement::Assign(result, Rvalue::Load(at(lent))));
    zero.push(&set(result, WORD, 0));
    let mut scope = BodyBuf::new();
    scope.push_cond(Copy(is_lent), &mut reading, &mut zero);

    let mut inside = BodyBuf::new();
    let fields = [Copy(word), Copy(word)];
    let built = Rvalue::Construct(Ty::Term(0), 0, List::new(&fields));
    inside.push(&Statement::Assign(both, built));
    inside.push(&Statement::Store(whole(), Copy(both)));
    inside.push_block(&mut choice);
    inside.push_storage(other, WORD, &mut scope);
    let mut body = BodyBuf::new();
    body.push_storage(variable, Ty::Term(0), &mut inside);
    body.push(&Statement::Return(Copy(result)));

    let (pointer, pair) = (Ty::NonNull, Ty::Term(0));
    let variables = [pointer, pointer, Ty::Bool, pointer, WORD, pair];
    defined(&[WORD, Ty::Bool], &variables, &body)
}

/// Each flag lends a field of another variable, and the last loan is read.
fn chain(flags: u32) -> Defined {
    let (word, lent, result, both, first) = (flags, flags + 1, flags + 2, flags + 3, flags + 4);
    let second = [Projection::Field(0, 1)];
    let whole = |index| Place {
        ty: Ty::Term(0),
        ..at(first + index)
    };
    let lend = |index| {
        let field = Place {
            projections: List::new(&second),
            ..whole(index)
        };
        Statement::Assign(lent, Rvalue::AddressOf(field))
    };

    let mut body = BodyBuf::new();
    let fields = [Copy(word), Copy(word)];
    let built = Rvalue::Construct(Ty::Term(0), 0, List::new(&fields));
    body.push(&Statement::Assign(both, built));
    for index in 0..=flags {
        body.push(&Statement::Store(whole(index), Copy(both)));
    }
    body.push(&lend(flags));
    for flag in 0..flags {
        let (mut lending, mut nothing) = (BodyBuf::new(), BodyBuf::new());
        lending.push(&lend(flag));
        body.push_cond(Copy(flag), &mut lending, &mut nothing);
    }
    body.push(&Statement::Assign(result, Rvalue::Load(at(lent))));
    for index in 0..=flags {
        let mut outer = BodyBuf::new();
        outer.push_storage(first + index, Ty::Term(0), &mut body);
        body = outer;
    }
    body.push(&Statement::Return(Copy(result)));

    let mut parameters = vec![Ty::Bool; flags as usize];
    parameters.push(WORD);
    let mut variables = vec![Ty::NonNull, WORD, Ty::Term(0)];
    variables.extend(vec![Ty::NonNull; flags as usize + 1]);
    defined(&parameters, &variables, &body)
}

fn defined(parameters: &[Ty], variables: &[Ty], body: &BodyBuf) -> Defined {
    let mut terms = TermBuf::new();
    terms.push(&Term::Named(ItemId::from_bits(PAIR), List::empty()));
    let function = PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(parameters),
        result: WORD,
        variables: List::new(variables),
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
        ty: WORD,
        projections: List::empty(),
    }
}
