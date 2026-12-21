// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks that a session serves generated programs to their end, whoever reads its code.

use base::{ItemId, Name};
use codegen::BuildError;
use flat::Backend;
use layout::{ItemMap, Layouts};
use limits::CompilationConfig;
use mir::{Generics, PackedFunction};
use mir_library::{Bodies, Source};
use pool::Pool;
use specializer::{
    DEFAULT_FUEL, Declared, Defined, Hint, Library, Policy, Session, Shelf, Written,
};
use test_programs::{FIRST_DENSE_SEED, FIRST_O3_SEED, Program, generate};
use x64_backend::{Signature, Signatures};

const PROGRAMS: u64 = 40;

fn main() {
    let name = Name::new("item");
    let (mut is_whole, mut forgot, mut count) = (true, true, 0);
    let mut shared = Backend::new();
    for index in 0..PROGRAMS {
        let program = generate([FIRST_O3_SEED, FIRST_DENSE_SEED][(index % 2) as usize] + index / 2);
        let shelf = shelf_of(&program, &name, index);
        let library = Library::new(&shelf, Vec::new(), CompilationConfig::default());
        is_whole &= stays_whole(&program, &library);
        forgot &= forgets(&program, &library, &mut shared, &mut count);
    }
    println!("stays whole: {}", is_whole);
    println!("one backend serves every session: {}", forgot && count > 0);
    println!(
        "fuel refuses a clash: {}",
        refuses_clash(&generate(FIRST_O3_SEED), &name)
    );
}

/// Gives two functions one id.
fn refuses_clash(program: &Program, name: &Name) -> bool {
    let mut functions = Vec::new();
    for (_, function) in &program.functions {
        functions.push(mir_library::Defined {
            id: ItemId::root("clash"),
            name: name.clone(),
            header: None,
            source: Some(Source::new(function.clone(), mir_library::Hint::UNMARKED)),
        });
    }
    let own = Bodies::new(functions, Vec::new(), Vec::new());
    let outcome = objects::specialize(
        "broken",
        &own,
        &[],
        Policy::new(DEFAULT_FUEL),
        CompilationConfig::default(),
        &Pool::new(1),
    );
    matches!(outcome, Err(BuildError::SameId(_)))
}

fn shelf_of<'a>(program: &'a Program, name: &'a Name, seed: u64) -> Shelf<'a> {
    let mut shelf = Shelf::new();
    for (id, declaration) in &program.declarations {
        shelf.declare(*id, Declared { name, declaration });
    }
    for (id, function) in &program.functions {
        let hints = [Hint::Inline, Hint::Never, Hint::Unmarked];
        shelf.define(
            *id,
            Defined {
                name,
                header: None,
                body: Some(function),
                hint: hints[((seed + id.to_bits()) % 3) as usize],
                is_generic: function.get().generics.parameter_count > 0,
            },
        );
    }
    shelf
}

fn new<'a>(library: &'a Library<'a, 'a>) -> Session<'a> {
    Session::new(ItemId::root("broken"), library, Policy::new(DEFAULT_FUEL))
}

fn stays_whole(program: &Program, library: &Library<'_, '_>) -> bool {
    let mut items = ItemMap::new(CompilationConfig::default());
    for (id, declaration) in &program.declarations {
        items.insert(*id, &declaration.get());
    }
    let mut owned = Vec::new();
    for (id, packed) in &program.functions {
        let function = packed.get();
        let layouts = layouts(&function.generics, &items);
        let parameters = function.parameters.clone();
        owned.push((*id, Signature::new(parameters, function.result, &layouts)));
    }
    let mut signatures = Signatures::new();
    for (id, signature) in &owned {
        signatures.insert(*id, signature);
    }

    let (mut session, mut backend) = (new(library), Backend::new());
    let (mut made, mut is_whole) = (Vec::new(), true);
    for (id, _) in &program.functions {
        if let Ok(mut written) = session.function(*id) {
            made.push((*id, use_code(&mut written, &mut backend)));
        }
        while let Some(instance) = session.next_instance() {
            is_whole &= session.describe().is_some();
            if let Ok(mut written) = session.write() {
                made.push((instance.id, use_code(&mut written, &mut backend)));
            }
        }
    }
    for (id, packed) in made.iter().chain(&program.functions) {
        let function = packed.get();
        backend.compile(
            *id,
            &function,
            &layouts(&function.generics, &items),
            &signatures,
        );
    }
    is_whole && session.describe().is_none()
}

fn use_code(written: &mut Written<'_, '_>, backend: &mut Backend) -> PackedFunction {
    written.summary();
    backend.compile_code(written);
    written.pack()
}

fn layouts<'a>(generics: &Generics<'_>, mut items: &'a ItemMap) -> Layouts<'a> {
    Layouts::new(generics, &mut items).expect("every item is there")
}

/// A backend that has served other sessions writes what a new one does.
fn forgets(
    program: &Program,
    library: &Library<'_, '_>,
    shared: &mut Backend,
    count: &mut usize,
) -> bool {
    let codes = compiled(program, library, shared);
    *count += codes.iter().filter(|it| it.is_some()).count();
    codes == compiled(program, library, &mut Backend::new())
}

fn compiled(
    program: &Program,
    library: &Library<'_, '_>,
    backend: &mut Backend,
) -> Vec<Option<Vec<u8>>> {
    let mut session = new(library);
    let mut codes = Vec::new();
    for (id, _) in &program.functions {
        if let Ok(mut written) = session.function(*id) {
            let code = backend.compile_code(&mut written);
            codes.push(code.map(|it| it.bytes().to_vec()));
        }
    }
    codes
}
