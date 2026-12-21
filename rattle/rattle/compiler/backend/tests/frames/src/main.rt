// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks that each backend takes a frame up to its limit.

use base::ItemId;
use layout::{ItemMap, Layouts};
use limits::{CompilationConfig, MAX_FLAT_FRAME_BYTES, MAX_FLAT_VALUE_BYTES, MAX_OFFSET};
use mir::{
    BodyBuf, Entry, Function, Generics, IntTy, List, Operand, PackedFunction, Place, Rvalue,
    Statement, Term, TermBuf, Ty,
};
use o3::{Options, Tables};
use x64_backend::{Scratch, Signatures};

const TOO_MANY_BYTES: u64 = MAX_OFFSET as u64 + 1;

/// More than a backend adds to the locals of these functions.
const SPARE_BYTES: u64 = 256;

#[derive(Clone, Copy, Debug)]
enum Backend {
    OnePass,
    Flat,
    O3,
}

fn main() {
    for backend in [Backend::OnePass, Backend::Flat, Backend::O3] {
        let too_many = match backend {
            Backend::Flat => MAX_FLAT_FRAME_BYTES as u64 + 1,
            _ => TOO_MANY_BYTES,
        };
        for bytes in [too_many - SPARE_BYTES, too_many] {
            // O3 has no room for many values.
            let largest = match backend {
                Backend::O3 => TOO_MANY_BYTES / 4,
                _ => MAX_FLAT_VALUE_BYTES,
            };
            let takes = compiles(backend, &holder(bytes, largest).get());
            println!("{:?} takes {} bytes of locals: {}", backend, bytes, takes);
        }
    }
}

fn compiles(backend: Backend, function: &Function<'_>) -> bool {
    let id = ItemId::root("holder");
    let items = ItemMap::new(CompilationConfig::default());
    let signatures = Signatures::new();
    let Ok(layouts) = Layouts::new(&function.generics, &mut &items) else {
        return false;
    };

    match backend {
        Backend::OnePass => {
            let mut scratch = Scratch::new();
            x64_backend::compile(id, function, &layouts, &signatures, true, &mut scratch).is_ok()
        }
        Backend::Flat => {
            let mut flat = flat::Backend::new();
            flat.compile(id, function, &layouts, &signatures).is_some()
        }
        Backend::O3 => {
            let options = Options::usual();
            o3::compile(id, function, &layouts, &signatures, options, zeroed()).is_ok()
        }
    }
}

/// Loads arrays that have this many bytes in all, and stores them after a write that may change their source.
fn holder(bytes: u64, largest: u64) -> PackedFunction {
    let (mut terms, mut variables, mut body) = (TermBuf::new(), Vec::new(), BodyBuf::new());
    let byte = Ty::Int(IntTy::U8);
    let whole = Ty::Term(terms.push(&Term::FixedArray(byte, largest)));
    let rest = Ty::Term(terms.push(&Term::FixedArray(byte, bytes % largest)));
    variables.resize((bytes / largest) as usize, whole);
    variables.push(rest);

    let mut local = 0;
    for &ty in &variables {
        local += 1;
        body.push(&Statement::Assign(local, Rvalue::Load(pointee(ty))));
    }
    body.push(&Statement::Store(pointee(byte), Operand::Constant(byte, 0)));
    local = 0;
    for &ty in &variables {
        local += 1;
        body.push(&Statement::Store(pointee(ty), Operand::Copy(local)));
    }
    body.push(&Statement::Return(Operand::Constant(Ty::Unit, 0)));

    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[Ty::NonNull]),
        result: Ty::Unit,
        variables: List::new(&variables),
        entry: Entry::Start,
        body: body.as_body(),
    })
}

fn pointee(ty: Ty) -> Place<'static> {
    Place {
        pointer: Operand::Copy(0),
        ty,
        projections: List::empty(),
    }
}

fn zeroed() -> &'static mut Tables {
    Box::leak(Box::new(o3_worker::zeroed::tables().expect("room for the tables")))
}
