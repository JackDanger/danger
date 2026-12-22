// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use base::{ItemId, Name};
use limits::CompilationConfig;
use mir::Operand::Copy;
use mir::{
    BodyBuf, Entry, Function, FunctionRef, Generics, IntTy, List, PackedFunction, Rvalue,
    Statement, Ty,
};
use object::Code;
use specializer::{DEFAULT_FUEL, Policy, Session, Shelf};

const BYTE: Ty = Ty::Int(IntTy::U8);

/// Calls the C function that it is given, with a pointer to itself.
fn pointing(pointer: Rvalue<'_>) -> PackedFunction {
    let mut body = BodyBuf::new();
    body.push(&Statement::Assign(1, pointer));
    let callee = FunctionRef::IndirectC(Copy(0));
    body.push(&Statement::Call(2, callee, List::new(&[Copy(1)])));
    body.push(&Statement::Return(Copy(2)));
    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: List::empty(),
        },
        parameters: List::new(&[Ty::RawPointer]),
        result: BYTE,
        variables: List::new(&[Ty::RawPointer, BYTE]),
        entry: Entry::Start,
        body: body.as_body(),
    })
}

fn id() -> ItemId {
    ItemId::root("f")
}

fn shelf_with<'a>(name: &'a Name, packed: &'a PackedFunction) -> Shelf<'a> {
    let mut shelf = Shelf::new();
    let defined = specializer::Defined {
        name,
        header: None,
        body: Some(packed),
        hint: specializer::Hint::Unmarked,
        is_generic: false,
    };
    shelf.define(id(), defined);
    shelf
}

fn from_code(packed: &PackedFunction) -> Vec<u8> {
    let name = Name::new("f");
    let shelf = shelf_with(&name, packed);
    specialized_from(&shelf)
}

fn specialized_from<'s, 'a>(shelf: &'s Shelf<'a>) -> Vec<u8> {
    let library = specializer::Library::new(shelf, Vec::new(), CompilationConfig::default());
    specialized_in(&library)
}

fn specialized_in<'a>(library: &'a specializer::Library<'a, 'a>) -> Vec<u8> {
    let mut session = Session::new(id(), library, Policy::new(DEFAULT_FUEL));
    specialized(&mut session)
        .expect("it is compiled")
        .bytes()
        .to_vec()
}

fn specialized(session: &mut Session<'_>) -> Option<Code> {
    match session.function(id()) {
        Ok(mut written) => flat::Backend::new().compile_code(&mut written),
        Err(_idle) => None,
    }
}

#[test]
fn pointers_to_functions_need_no_second_reader() {
    let own = FunctionRef::Function(id(), List::empty());
    assert!(!from_code(&pointing(Rvalue::FunctionPointer(own))).is_empty());
    assert!(!from_code(&pointing(Rvalue::CFunctionPointer(id()))).is_empty());
}
