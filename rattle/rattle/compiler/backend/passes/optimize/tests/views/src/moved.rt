// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A variable of many parts stays in memory if it is often moved whole.

use crate::{MAIN, WORD};
use base::{ItemId, Name};
use mir::Operand::Copy;
use mir::{
    BodyBuf, Declaration, Entry, Function, Generics, List, PackedDeclaration, PackedFunction,
    Place, Projection, Repr, Rvalue, Statement, Term, TermBuf, Ty, TypeDefinition, VariantBuf,
};
use mir_library::{Declared, Defined, Hint, Source};

const ROW: u64 = 4;

const GRID: u64 = 5;

const SIDE: u32 = 12;

pub fn row() -> Declared {
    fields(ROW, WORD)
}

pub fn grid() -> Declared {
    fields(GRID, Ty::Term(0))
}

/// A struct of `SIDE` fields of the type. Term 0 is a row.
fn fields(id: u64, field: Ty) -> Declared {
    let (mut variants, mut terms) = (VariantBuf::new(), TermBuf::new());
    if id != ROW {
        terms.push(&Term::Named(ItemId::from_bits(ROW), List::empty()));
    }
    variants.push(&List::new(&[field; SIDE as usize]));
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
        id: ItemId::from_bits(id),
        name: Name::new("Fields"),
        declaration,
    }
}

/// What a loop repeats.
#[derive(Clone, Copy)]
pub enum Repeats {
    Nothing,
    Writes,
    Both,
}

/// Stores its parameter, copies all out so many times, and writes a word of each row.
pub fn moving(moves: u32, repeats: Repeats) -> Defined {
    let (value, word, out, is_done, pointer, whole) = (0, 1, 2, 3, 4, 5);
    let at = |pointer, steps| Place {
        pointer: Copy(pointer),
        ty: Ty::Term(0),
        projections: List::new(steps),
    };
    let mut cells = Vec::new();
    for row in 0..SIDE {
        cells.push([Projection::Field(0, row), Projection::Field(0, row)]);
    }

    let (mut copies, mut writes, mut end) = (BodyBuf::new(), BodyBuf::new(), BodyBuf::new());
    for _ in 0..moves {
        copies.push(&Statement::Assign(whole, Rvalue::Load(at(pointer, &[]))));
        copies.push(&Statement::Store(at(out, &[]), Copy(whole)));
    }
    for cell in &cells {
        writes.push(&Statement::Store(at(pointer, cell), Copy(word)));
    }
    end.push(&Statement::Assign(whole, Rvalue::Load(at(pointer, &[]))));
    end.push(&Statement::Store(at(out, &[]), Copy(whole)));
    end.push(&Statement::Return(Copy(word)));

    let (mut inner, mut turn, mut body) = (BodyBuf::new(), BodyBuf::new(), BodyBuf::new());
    inner.push(&Statement::Store(at(pointer, &[]), Copy(value)));
    if let Repeats::Both = repeats {
        turn.append(&mut copies);
    }
    inner.append(&mut copies);
    if let Repeats::Nothing = repeats {
        inner.append(&mut writes);
        inner.append(&mut end);
    } else {
        let flag = Place {
            pointer: Copy(out),
            ty: Ty::Bool,
            projections: List::empty(),
        };
        turn.append(&mut writes);
        turn.push(&Statement::Assign(is_done, Rvalue::Load(flag)));
        let (mut leave, mut around) = (BodyBuf::new(), BodyBuf::new());
        leave.push(&Statement::Exit(1));
        turn.push_cond(Copy(is_done), &mut leave, &mut BodyBuf::new());
        around.push_loop(&mut turn);
        inner.push_block(&mut around);
        inner.append(&mut end);
    }
    body.push_storage(pointer, Ty::Term(0), &mut inner);
    body.push(&Statement::Unreachable);

    let mut terms = TermBuf::new();
    terms.push(&Term::Named(ItemId::from_bits(GRID), List::empty()));
    let function = PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[Ty::Term(0), WORD, Ty::NonNull]),
        result: WORD,
        variables: List::new(&[Ty::Bool, Ty::NonNull, Ty::Term(0)]),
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
