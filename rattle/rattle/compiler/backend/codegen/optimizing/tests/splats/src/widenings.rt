// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks that a cast of lanes to four times their width is one instruction for 256 bits.

use base::ItemId;
use layout::{ItemMap, Layouts};
use limits::CompilationConfig;
use mir::Operand::{Constant, Copy};
use mir::{
    BodyBuf, Entry, Function, Generics, IntTy, List, Local, PackedFunction, Place, Rvalue,
    Statement, Term, TermBuf, Ty, VectorOp,
};
use o3_worker::Worker;
use x64_backend::Signatures;

pub fn all(worker: &mut Worker) {
    let casts = [
        ("u8 to u32", IntTy::U8, IntTy::U32, 8, 0x31),
        ("i8 to i32", IntTy::I8, IntTy::I32, 8, 0x21),
        ("u16 to u64", IntTy::U16, IntTy::U64, 4, 0x34),
        ("i16 to i64", IntTy::I16, IntTy::I64, 4, 0x24),
    ];
    for (name, from, to, count, opcode) in casts {
        let function = widens(Ty::Int(from), Ty::Int(to), count);
        match occurrences(&function.get(), opcode, worker) {
            Some(found) => println!("{name}: {found}"),
            None => println!("declined"),
        }
    }
}

fn place<'a>(pointer: Local, ty: Ty) -> Place<'a> {
    Place {
        pointer: Copy(pointer),
        ty,
        projections: List::empty(),
    }
}

/// Given pointers to two vectors and to the places of their results, it widens both.
fn widens(from: Ty, to: Ty, count: u32) -> PackedFunction {
    let mut terms = TermBuf::new();
    let narrow = Ty::Term(terms.push(&Term::FixedSimd(from, count)));
    let wide = Ty::Term(terms.push(&Term::FixedSimd(to, count)));
    let mut body = BodyBuf::new();
    for k in 0..2 {
        let cast = VectorOp::EachLane(Rvalue::TruncatingCast(from, to, Copy(4 + k)));
        body.push(&Statement::Assign(4 + k, Rvalue::Load(place(k, narrow))));
        body.push(&Statement::Vector(6 + k, cast));
        body.push(&Statement::Store(place(2 + k, wide), Copy(6 + k)));
    }
    body.push(&Statement::Return(Constant(Ty::Unit, 0)));

    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[Ty::NonNull, Ty::NonNull, Ty::NonNull, Ty::NonNull]),
        result: Ty::Unit,
        variables: List::new(&[narrow, narrow, wide, wide]),
        entry: Entry::Start,
        body: body.as_body(),
    })
}

/// How often the code has the opcode on 256 bits.
fn occurrences(function: &Function<'_>, opcode: u8, worker: &mut Worker) -> Option<usize> {
    let items = ItemMap::new(CompilationConfig::default());
    let layouts = Layouts::new(&function.generics, &mut &items).ok()?;
    let (id, signatures) = (ItemId::root("tested"), Signatures::new());
    let compiled = worker.compile(id, function, &layouts, &signatures).ok()?;
    let pairs = compiled.code.bytes().windows(2);
    Some(
        pairs
            .filter(|pair| pair[0] == 0x7D && pair[1] == opcode)
            .count(),
    )
}
