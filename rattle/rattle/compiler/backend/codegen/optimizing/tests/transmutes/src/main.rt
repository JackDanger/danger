// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks that bytes read as another type go straight to where they are stored.

use base::{ItemId, Name};
use layout::{ItemMap, Layouts};
use limits::CompilationConfig;
use mid::Inst;
use mir::Operand::{Constant, Copy};
use mir::{
    BodyBuf, Entry, Function, Generics, IntTy, Intrinsic, List, PackedFunction, Place, Rvalue,
    Statement, Term, TermBuf, Ty,
};
use mir_library::{Bodies, Defined, Hint, Library, Source};
use mir_optimizer::Budget;
use pool::Pool;
use rewritten::optimize;
use to_mid::lower;
use x64_backend::Signatures;

const ROW: Ty = Ty::Term(1);

const ROOM: Ty = Ty::Term(2);

const ROW_LENGTH: u64 = 100;

const MAIN: u64 = 1;

fn main() {
    let blank = Rvalue::Operand(Constant(ROOM, 0));
    show("nothing", storing(blank));
    show("an argument", storing(Rvalue::Operand(Copy(1))));
}

fn show(name: &str, defined: Defined) {
    let crates = vec![Bodies::new(vec![defined], Vec::new(), Vec::new())];
    let library = Library::new(&crates, CompilationConfig::default());
    let main = ItemId::from_bits(MAIN);
    let optimized = optimize(main, &crates[0], &library, Budget::large(), &Pool::new(1));
    let source = optimized.functions()[0].source.as_ref();
    let function = source.expect("it has a body").function.get();

    let items = ItemMap::new(CompilationConfig::default());
    let Ok(layouts) = Layouts::new(&function.generics, &mut &items) else {
        return;
    };
    match lower(main, &function, &layouts, &Signatures::new()) {
        Ok(lowered) => println!("{}: {} writes", name, writes(&lowered.graph.instructions)),
        Err(_) => println!("{}: declined", name),
    }
}

fn writes(instructions: &[Inst]) -> usize {
    let mut count = 0;
    for instruction in instructions {
        if let Inst::Store { .. } | Inst::Copy { .. } = instruction {
            count += 1;
        }
    }
    count
}

/// Reads the room as a row, and stores it through the first parameter.
fn storing(room: Rvalue<'_>) -> Defined {
    let mut terms = TermBuf::new();
    terms.push(&Term::MaybeUninit(Ty::Int(IntTy::U64)));
    terms.push(&Term::FixedArray(Ty::Term(0), ROW_LENGTH));
    terms.push(&Term::MaybeUninit(ROW));

    let mut body = BodyBuf::new();
    body.push(&Statement::Assign(2, room));
    let source = [Copy(2)];
    let row = Rvalue::Intrinsic(Intrinsic::Transmute(ROOM, ROW), List::new(&source));
    body.push(&Statement::Assign(3, row));
    let place = Place {
        pointer: Copy(0),
        ty: ROW,
        projections: List::empty(),
    };
    body.push(&Statement::Store(place, Copy(3)));
    body.push(&Statement::Return(Constant(Ty::Unit, 0)));

    let function = PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[Ty::RawPointer, ROOM]),
        result: Ty::Unit,
        variables: List::new(&[ROOM, ROW]),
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
