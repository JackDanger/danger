// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The types that the programs share, and the items around a body.

use base::{ItemId, Name};
use mir::{
    BodyBuf, Declaration, Entry, Function, Generics, IntTy, List, PackedDeclaration,
    PackedFunction, Repr, Term, TermBuf, Ty, TypeDefinition, VariantBuf,
};
use mir_library::{Bodies, Declared, Defined, Hint, Source};

pub const BYTE: Ty = Ty::Int(IntTy::U8);

/// `struct Single(u8);`
pub const SINGLE: Ty = Ty::Term(0);

/// `struct Pair(u8, u8);`
pub const PAIR: Ty = Ty::Term(1);

/// `struct Wide<const N>(u8, Marker<Simd<u8, N>>);` with `struct Marker<T>;`
pub const WIDE: Ty = Ty::Term(3);

/// Also `Pair`. The optimizer gives it another number, since it comes after `COLLIDING`.
pub const PAIR_AGAIN: Ty = Ty::Term(5);

pub const MAIN: u64 = 10;

pub const IDENTITY: u64 = 11;

const SINGLE_ID: u64 = 1;

const PAIR_ID: u64 = 2;

const MARKER_ID: u64 = 3;

const WIDE_ID: u64 = 4;

/// A constant whose term has the same hash as `Pair`'s.
const COLLIDING: u64 = 0x1bcd_da40_8989_7c00;

pub fn program(functions: Vec<Defined>) -> Bodies {
    let mut terms = TermBuf::new();
    terms.push(&Term::Type(BYTE));
    terms.push(&Term::Simd(1, 0));
    terms.push(&Term::Named(ItemId::from_bits(MARKER_ID), List::new(&[2])));
    let declarations = vec![
        declare(SINGLE_ID, 0, &TermBuf::new(), &[BYTE]),
        declare(PAIR_ID, 0, &TermBuf::new(), &[BYTE, BYTE]),
        declare(MARKER_ID, 1, &TermBuf::new(), &[]),
        declare(WIDE_ID, 1, &terms, &[BYTE, Ty::Term(3)]),
    ];
    Bodies::new(functions, declarations, Vec::new())
}

fn declare(id: u64, parameter_count: u32, terms: &TermBuf, fields: &[Ty]) -> Declared {
    let mut variants = VariantBuf::new();
    variants.push(&List::new(fields));
    let declaration = PackedDeclaration::new(&Declaration::Type(TypeDefinition {
        generics: Generics {
            parameter_count,
            terms: terms.as_list(),
        },
        variants: variants.as_list(),
        repr: Repr::default(),
        hides_niche: false,
    }));
    Declared {
        id: ItemId::from_bits(id),
        name: Name::new("type"),
        declaration,
    }
}

/// A function of one byte, whose `WIDE` has this many lanes.
pub fn function(id: u64, lanes: u64, variables: &[Ty], returned: Ty, body: &BodyBuf) -> Defined {
    let mut terms = TermBuf::new();
    terms.push(&Term::Named(ItemId::from_bits(SINGLE_ID), List::empty()));
    terms.push(&Term::Named(ItemId::from_bits(PAIR_ID), List::empty()));
    terms.push(&Term::Const(lanes));
    terms.push(&Term::Named(ItemId::from_bits(WIDE_ID), List::new(&[2])));
    terms.push(&Term::Const(COLLIDING));
    terms.push(&Term::Named(ItemId::from_bits(PAIR_ID), List::empty()));

    let function = PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[BYTE]),
        result: returned,
        variables: List::new(variables),
        entry: Entry::Start,
        body: body.as_body(),
    });
    Defined {
        id: ItemId::from_bits(id),
        name: Name::new("function"),
        header: None,
        source: Some(Source::new(function, Hint::INLINE)),
    }
}
