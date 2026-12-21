// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A variable leaves memory if it is lent only in an arm that an earlier test rules out. A test of a
//! variant goes if the arms that can be reached end alike.

use base::{ItemId, Name};
use limits::CompilationConfig;
use mir::Operand::{Constant, Copy};
use mir::{
    ArmBuf, BodyBuf, Declaration, Entry, Function, Generics, IntTy, List, Local, PackedDeclaration,
    PackedFunction, Place, Preorder, Projection, Repr, Rvalue, Statement, Term, TermBuf, Ty,
    TypeDefinition, VariantBuf,
};
use mir_library::{Bodies, Declared, Defined, Hint, Library, Source};
use mir_optimizer::Budget;
use pool::Pool;
use rewritten::optimize;

const WORD: Ty = Ty::Int(IntTy::U32);

const EITHER: u64 = 1;

const MAIN: u64 = 2;

/// With a walk for each variable that has to stay in memory, so many would outlast the time limit.
const MANY: u32 = 10_000;

fn main() {
    for leaving in [1, 0] {
        let left = accesses(testing_twice(leaving));
        println!("variant {leaving} leaves: {left} loads and stores");
    }
    let left = accesses(testing_early(MANY));
    println!("{MANY} variables read after all are tested: {left} loads and stores");
    for (second, is_reached) in [(7, false), (8, false), (7, true)] {
        let left = switches(returning(second, is_reached));
        println!("7 or {second}, last arm reached {is_reached}: {left} switches");
    }
}

fn accesses(function: Defined) -> u32 {
    count(function, |it| {
        matches!(
            it,
            Statement::Assign(_, Rvalue::Load(_)) | Statement::Store(..)
        )
    })
}

fn switches(function: Defined) -> u32 {
    count(function, |it| matches!(it, Statement::Switch(..)))
}

fn count(function: Defined, counts: impl Fn(&Statement<'_>) -> bool + Drop) -> u32 {
    let crates = vec![Bodies::new(vec![function], vec![either()], Vec::new())];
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

fn either() -> Declared {
    let mut variants = VariantBuf::new();
    variants.push(&List::new(&[WORD]));
    variants.push(&List::new(&[WORD]));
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
        id: ItemId::from_bits(EITHER),
        name: Name::new("Either"),
        declaration,
    }
}

/// Returns early if its variable has this variant. Then it tests again, and hands out the address of
/// variant 1's field.
fn testing_twice(leaving: u128) -> Defined {
    let (value, out, variable, first, second, lent) = (0, 1, 2, 3, 4, 5);
    let field = [Projection::Field(1, 0)];
    let mut inner = BodyBuf::new();
    inner.push(&Statement::Store(at(variable, &[]), Copy(value)));
    inner.push(&Statement::Assign(first, Rvalue::VariantAt(at(variable, &[]))));
    let mut early = BodyBuf::new();
    early.push(&Statement::Return(Constant(WORD, 7)));
    let mut arms = ArmBuf::new();
    arms.push_arm(List::new(&[1 - leaving]), &mut BodyBuf::new());
    inner.push_switch(Copy(first), &mut arms, &mut early);

    inner.push(&Statement::Assign(second, Rvalue::VariantAt(at(variable, &[]))));
    let mut lending = BodyBuf::new();
    lending.push(&Statement::Assign(lent, Rvalue::AddressOf(at(variable, &field))));
    let kept = Place {
        pointer: Copy(out),
        ty: Ty::NonNull,
        projections: List::empty(),
    };
    lending.push(&Statement::Store(kept, Copy(lent)));
    let mut arms = ArmBuf::new();
    arms.push_arm(List::new(&[1]), &mut lending);
    inner.push_switch(Copy(second), &mut arms, &mut BodyBuf::new());
    inner.push(&Statement::Return(Copy(second)));
    let mut body = BodyBuf::new();
    body.push_storage(variable, Ty::Term(0), &mut inner);
    let variables = [Ty::NonNull, WORD, WORD, Ty::NonNull];
    defined(&[Ty::Term(0), Ty::NonNull], &variables, &body)
}

/// Fills and tests each variable inside the storage of those before it, and reads their fields last.
fn testing_early(count: u32) -> Defined {
    let (source, out, value, tag, word, first) = (0, 1, 2, 3, 4, 5);
    let field = [Projection::Field(1, 0)];
    let mut body = BodyBuf::new();
    for variable in first..first + count {
        body.push(&Statement::Assign(word, Rvalue::Load(at(variable, &field))));
        let kept = Place {
            pointer: Copy(out),
            ty: WORD,
            projections: List::empty(),
        };
        body.push(&Statement::Store(kept, Copy(word)));
    }
    for variable in (first..first + count).rev() {
        let mut inner = BodyBuf::new();
        inner.push(&Statement::Assign(value, Rvalue::Load(at(source, &[]))));
        inner.push(&Statement::Store(at(variable, &[]), Copy(value)));
        inner.push(&Statement::Assign(tag, Rvalue::VariantAt(at(variable, &[]))));
        let mut early = BodyBuf::new();
        early.push(&Statement::Return(Constant(WORD, 7)));
        let mut arms = ArmBuf::new();
        arms.push_arm(List::new(&[1]), &mut BodyBuf::new());
        inner.push_switch(Copy(tag), &mut arms, &mut early);
        inner.append(&mut body);
        body = BodyBuf::new();
        body.push_storage(variable, Ty::Term(0), &mut inner);
    }
    body.push(&Statement::Return(Constant(WORD, 0)));
    let mut variables = vec![Ty::Term(0), WORD, WORD];
    variables.resize(3 + count as usize, Ty::NonNull);
    defined(&[Ty::NonNull, Ty::NonNull], &variables, &body)
}

/// Returns 7 for variant 0 of what its argument points to, and `second` for variant 1.
fn returning(second: u64, is_reached: bool) -> Defined {
    let (pointer, tag) = (0, 1);
    let mut body = BodyBuf::new();
    body.push(&Statement::Assign(tag, Rvalue::VariantAt(at(pointer, &[]))));
    let mut arms = ArmBuf::new();
    for (key, value) in [(0, 7), (1, second)] {
        let mut arm = BodyBuf::new();
        arm.push(&Statement::Return(Constant(WORD, value)));
        arms.push_arm(List::new(&[key]), &mut arm);
    }
    let mut last = BodyBuf::new();
    last.push(&if is_reached {
        Statement::Return(Constant(WORD, 9))
    } else {
        Statement::Unreachable
    });
    body.push_switch(Copy(tag), &mut arms, &mut last);
    defined(&[Ty::NonNull], &[WORD], &body)
}

fn defined(parameters: &[Ty], variables: &[Ty], body: &BodyBuf) -> Defined {
    let mut terms = TermBuf::new();
    terms.push(&Term::Named(ItemId::from_bits(EITHER), List::empty()));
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

fn at(pointer: Local, steps: &[Projection]) -> Place<'_> {
    Place {
        pointer: Copy(pointer),
        ty: Ty::Term(0),
        projections: List::new(steps),
    }
}
