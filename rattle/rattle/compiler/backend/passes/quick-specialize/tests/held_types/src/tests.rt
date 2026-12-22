// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use base::{ItemId, Name};
use limits::CompilationConfig;
use mir::Operand::{Constant, Copy};
use mir::{
    BodyBuf, Declaration, Entry, Function, Generics, IntTy, List, PackedDeclaration,
    PackedFunction, Place, Repr, Rvalue, Statement, Term, TermBuf, Ty, TypeDefinition, VariantBuf,
};
use specializer::{DEFAULT_FUEL, Declared, Defined, Hint, Library, Policy, Session, Shelf};

const BYTE: Ty = Ty::Int(IntTy::U8);

/// An item's id is its index.
type Program = Vec<PackedDeclaration>;

fn named(id: usize, arguments: &[u32]) -> Term<'_> {
    Term::Named(ItemId::from_bits(id as u64), List::new(arguments))
}

fn declare(
    program: &mut Program,
    parameter_count: u32,
    terms: &[Term<'_>],
    variants: &[Vec<Ty>],
) -> usize {
    let (mut own, mut fields) = (TermBuf::new(), VariantBuf::new());
    for term in terms {
        own.push(term);
    }
    for variant in variants {
        fields.push(&List::new(variant));
    }
    let id = program.len();
    program.push(PackedDeclaration::new(&Declaration::Type(TypeDefinition {
        generics: Generics {
            parameter_count,
            terms: own.as_list(),
        },
        variants: fields.as_list(),
        repr: Repr::default(),
        hides_niche: false,
    })));
    id
}

/// Reads the variant behind its parameter, of the last type at `u8`.
fn reader(program: &Program, reads: u32) -> PackedFunction {
    let (mut terms, mut body) = (TermBuf::new(), BodyBuf::new());
    terms.push(&Term::Type(BYTE));
    let ty = Ty::Term(terms.push(&named(program.len().saturating_sub(1), &[0])));
    for _read in 0..reads {
        let place = Place {
            pointer: Copy(0),
            ty,
            projections: List::empty(),
        };
        body.push(&Statement::Assign(1, Rvalue::VariantAt(place)));
    }
    body.push(&Statement::Return(Constant(Ty::Unit, 0)));
    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[Ty::NonNull]),
        result: Ty::Unit,
        variables: List::new(&[Ty::Int(IntTy::U32)]),
        entry: Entry::Start,
        body: body.as_body(),
    })
}

fn is_specialized(program: &Program, depth: u32) -> bool {
    let (name, function) = (Name::new("item"), reader(program, 1));
    is_in_shelf(&shelf_with(&name, program, &function), depth)
}

fn shelf_with<'a>(name: &'a Name, program: &'a Program, body: &'a PackedFunction) -> Shelf<'a> {
    let mut shelf = Shelf::new();
    for (id, declaration) in program.iter().enumerate() {
        shelf.declare(ItemId::from_bits(id as u64), Declared { name, declaration });
    }
    let defined = Defined {
        name,
        header: None,
        body: Some(body),
        hint: Hint::Unmarked,
        is_generic: false,
    };
    shelf.define(ItemId::root("f"), defined);
    shelf
}

fn is_in_shelf<'s, 'a>(shelf: &'s Shelf<'a>, depth: u32) -> bool {
    is_in_library(&Library::new(shelf, Vec::new(), CompilationConfig::new(depth)))
}

fn is_in_library<'a>(library: &'a Library<'a, 'a>) -> bool {
    let mut session = Session::new(ItemId::root("f"), library, Policy::new(DEFAULT_FUEL));
    is_written(&mut session)
}

fn is_written(session: &mut Session<'_>) -> bool {
    session.function(ItemId::root("f")).is_ok()
}

/// An enum with this many variants, each with one record of ten options.
fn messages(count: usize) -> Program {
    let mut program = Vec::new();
    let option = declare(&mut program, 1, &[], &[vec![], vec![Ty::Term(0)]]);
    let record = declare(
        &mut program,
        1,
        &[named(option, &[0])],
        &[vec![Ty::Term(1); 10]],
    );
    let variants = vec![vec![Ty::Term(1)]; count];
    declare(&mut program, 1, &[named(record, &[0])], &variants);
    program
}

/// Each level has two of the level below, at the same argument or at two others.
fn levels(count: u32, differ: bool) -> Program {
    let mut program = Vec::new();
    let left = declare(&mut program, 1, &[], &[vec![]]);
    let right = declare(&mut program, 1, &[], &[vec![]]);
    let other = if differ { right } else { left };
    let mut below = declare(&mut program, 1, &[], &[vec![BYTE]]);
    for _level in 0..count {
        let terms = [
            named(left, &[0]),
            named(other, &[0]),
            named(below, &[1]),
            named(below, &[2]),
        ];
        below = declare(&mut program, 1, &terms, &[vec![Ty::Term(3), Ty::Term(4)]]);
    }
    program
}

#[test]
fn repeats_of_a_type_count_once() {
    assert!(is_specialized(&messages(10), 128));
    assert!(is_specialized(&messages(1000), 128));
    assert!(is_specialized(&messages(1000), 4));
    assert!(is_specialized(&levels(30, false), 128));
}

#[test]
fn different_types_count_as_for_a_layout() {
    assert!(is_specialized(&levels(14, true), 128));
    assert!(!is_specialized(&levels(16, true), 128));
    assert!(!is_specialized(&levels(60, true), 128));
}

/// An enum with this many written discriminants.
fn codes(count: i64, has_gaps: bool) -> Program {
    let (mut fields, mut numbers) = (VariantBuf::new(), Vec::new());
    for step in 0..count {
        fields.push(&List::empty());
        numbers.push(step.wrapping_mul(if has_gaps { step } else { 1 }));
    }
    let repr = Repr {
        discriminants: List::new(&numbers),
        ..Repr::default()
    };
    vec![PackedDeclaration::new(&Declaration::Type(TypeDefinition {
        generics: Generics {
            parameter_count: 1,
            terms: List::empty(),
        },
        variants: fields.as_list(),
        repr,
        hides_niche: false,
    }))]
}

fn is_specialized_with(program: &Program, reads: u32) -> bool {
    let (name, function) = (Name::new("item"), reader(program, reads));
    is_in_shelf(&shelf_with(&name, program, &function), 128)
}

#[test]
fn many_reads_of_many_tags_stay_as_written() {
    assert!(is_specialized_with(&codes(2000, true), 50));
    assert!(is_specialized_with(&codes(10, true), 10000));
    assert!(is_specialized_with(&codes(2000, false), 10000));
    assert!(!is_specialized_with(&codes(2000, true), 10000));
}
