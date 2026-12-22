// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Compiles each program's top crate with only what it reaches of the others' exports, and then with
//! less. The argument names the folder for the executables, and `runs` says what each has to print.

mod clashes;
mod damage;
mod excerpts;
mod holders;
mod layouts;
mod misses;

use base::ItemId;
use codegen::BuildError;
use limits::CompilationConfig;
use mir::{Body, Entry, Function, Generics, IntTy, List, PackedFunction, Ty};
use mir_library::{Bodies, StoredBodies, Visible, load_reached};
use object::Object;
use objects::{Compiled, DEFAULT_FUEL, Policy};
use pool::Pool;
use std::collections::HashSet;
use whole_programs::{Program, larger, with_thread_locals, written};

fn main() {
    let Some(folder) = std::env::args().nth(1) else {
        return;
    };
    let pool = Pool::new(1);

    let mut programs = written(&pool);
    programs.append(&mut with_thread_locals(&pool));
    let same = programs.iter().all(|it| misses_nothing(it, &pool));
    println!("nothing is missed: {}", same && programs.len() > 10);
    holders::report();

    for program in &larger(&pool) {
        println!("{}", program.name);
        println!("  nothing is missed: {}", misses_nothing(program, &pool));
        clashes::report(program, &pool);
        damage::report(program);
        excerpts::report(program);
        layouts::report(program);
        misses::report(program, &folder, &pool);
    }
}

/// The object also has what the linker is to compare, so a miss that matters changes it. It imports
/// all that it was given, so what wasn't reached is set aside, unless its code names that.
fn misses_nothing(program: &Program, pool: &Pool) -> bool {
    let exports = exports_of(program);
    let reached = load_reached(&top(program), &stored(&exports)).expect("sound files");
    let unreached = declared_only_in(&exports, &reached);
    match (
        compile(program, &exports, pool),
        compile(program, &[reached], pool),
    ) {
        (Ok(all), Ok(some)) => {
            let named = named_in(&all);
            let all = importing(&all, |id| !unreached.contains(&id) || named.contains(&id));
            bytes_of(&all, pool) == bytes_of(&some, pool)
        }
        (all, some) => format!("{:?}", all.err()) == format!("{:?}", some.err()),
    }
}

fn declared_only_in(exports: &[Bodies], reached: &Bodies) -> HashSet<ItemId> {
    let mut ids = HashSet::new();
    for export in exports {
        ids.extend(export.declarations().iter().map(|it| it.id));
    }
    for it in reached.declarations() {
        ids.remove(&it.id);
    }
    ids
}

fn named_in(object: &Object) -> HashSet<ItemId> {
    let mut ids = HashSet::new();
    for definition in object.batches().iter().flat_map(|it| it.definitions()) {
        let contents = definition.contents();
        ids.extend(
            contents
                .relocations()
                .iter()
                .filter_map(|it| it.target().item()),
        );
        ids.extend(
            contents
                .pointers()
                .iter()
                .filter_map(|it| it.target().item()),
        );
    }
    ids
}

/// The same definitions, with only these imports.
fn importing(object: &Object, keeps: impl Fn(ItemId) -> bool + Drop) -> Object {
    let mut imports = object.imports().to_vec();
    imports.retain(|it| it.symbol().item().is_none_or(|id| keeps(id)));
    Object::from_batches(object.batches().to_vec(), imports)
}

/// The corpus's headers keep their bodies' terms, and the runtime expects none of `main`.
fn top(program: &Program) -> Vec<Bodies> {
    let app = &program.bodies[0];
    let mut functions = app.functions().to_vec();
    for it in &mut functions {
        if it.id == program.main {
            it.header = Some(main_header());
        }
    }
    vec![Bodies::new(
        functions,
        app.declarations().to_vec(),
        Vec::new()
    )]
}

fn main_header() -> PackedFunction {
    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: List::empty(),
        },
        parameters: List::empty(),
        result: Ty::Int(IntTy::U8),
        variables: List::empty(),
        entry: Entry::Start,
        body: Body::empty(),
    })
}

fn exports_of(program: &Program) -> Vec<Bodies> {
    program.bodies.iter().skip(1).map(|it| export(it)).collect()
}

/// Unlike the driver's, the corpus's roots leave out the codegen interface's declarations.
fn export(bodies: &Bodies) -> Bodies {
    let mut roots = bodies.roots().to_vec();
    roots.extend(bodies.declarations().iter().map(|it| it.id));
    let (functions, declarations) = (bodies.functions().to_vec(), bodies.declarations().to_vec());
    Bodies::with_foreign(functions, declarations, roots, bodies.foreign().to_vec())
        .with_linked(bodies.linked().to_vec())
        .export(Visible::Generic)
}

fn stored(exports: &[Bodies]) -> Vec<StoredBodies> {
    let files = exports.iter().map(|it| encoding::to_bytes(it));
    files
        .map(|it| encoding::from_bytes(&it).expect("the same format"))
        .collect()
}

fn compile(program: &Program, below: &[Bodies], pool: &Pool) -> Result<Object, BuildError> {
    let Compiled { object, .. } = objects::specialize_program(
        "app",
        &top(program),
        below,
        Policy::new(DEFAULT_FUEL),
        CompilationConfig::default(),
        pool,
    )?;
    Ok(object)
}

fn bytes_of(object: &Object, pool: &Pool) -> Vec<u8> {
    object
        .to_chunks(pool)
        .ok()
        .expect("a small object")
        .concat()
}
