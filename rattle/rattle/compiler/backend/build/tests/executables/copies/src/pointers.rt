// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A function that points to a copy declares it, so the program's start needn't.

use crate::occurrences;
use backend::{Config, Scope, compile_crate_noting, rewrite_crate};
use base::ItemId;
use codegen::{BuildError, link_pieces, link_program, runtime_config};
use limits::CompilationConfig;
use mir::{BodyBuf, Entry, Function, Generics, IntTy, List, PackedFunction, Ty};
use mir_library::Bodies;
use o3_worker::Worker;
use object::{Object, Symbol, declaration_of_copy};
use pool::Pool;
use program_corpus::{Program, Way, budget, build, input_of, pointing, uncalled};

const CRATES: [&str; 9] = [
    "app", "codes", "std", "alloc", "global", "heap", "access", "os", "core",
];

/// The name of each copy begins so.
const COPY: &str = "codes::shifted#";

/// The tables of `uncalled`'s copies take more.
const SMALL_TABLE_SPACE: u64 = 4096;

pub fn check(folder: &str, workers: &mut Vec<Worker>, pool: &Pool) {
    let mut program = pointing(pool).expect("it compiles");
    program.bodies[0] = with_plain_main(&program);
    let whole = build(&program, Way::AtOnce(Scope::WholeProgram), workers, pool);
    write(folder, "pointing", &whole.expect("it builds"));

    let o3 = Config::o3(Scope::EachCrate);
    let mut all = Vec::new();
    for index in 0..CRATES.len() {
        all.push(object_of(&program, index, o3, workers, pool));
    }
    let (own, below) = (declared(&all[0]), declared(&all[1]));
    println!("declared at the start: {own} by app, {below} by codes");
    write(
        folder,
        "pointing-objects",
        &link(&all, pool).expect("it links"),
    );

    let fewer = without_thunks(&all[1]);
    let codes = std::mem::replace(&mut all[1], fewer);
    println!("without the copies' thunks: links {}", link(&all, pool).is_ok());
    all[1] = codes;

    // Here shared code asks for what the crate below has copies of.
    all[0] = object_of(&program, 0, Config::baseline(), workers, pool);
    write(
        folder,
        "pointing-shared",
        &link(&all, pool).expect("it links"),
    );

    let is_refused = is_refused(&program, workers, pool);
    println!("a link with no descriptions refuses: {is_refused}");

    let program = uncalled(pool).expect("it compiles");
    let mut input = input_of(&program);
    input.runtime = input.runtime.with_table_space(SMALL_TABLE_SPACE);
    let built = backend::build(input, Config::o3(Scope::WholeProgram), workers, pool);
    write(
        folder,
        "uncalled",
        &built.expect("it builds").bytes.to_vec(),
    );
}

/// With the header that a link of objects expects.
fn with_plain_main(program: &Program) -> Bodies {
    let app = &program.bodies[0];
    let mut functions = app.functions().to_vec();
    for it in &mut functions {
        if it.id == program.main {
            it.header = Some(PackedFunction::new(&Function {
                generics: Generics {
                    parameter_count: 0,
                    terms: List::empty(),
                },
                parameters: List::empty(),
                result: Ty::Int(IntTy::U8),
                variables: List::empty(),
                entry: Entry::Start,
                body: BodyBuf::new().as_body(),
            }));
        }
    }
    Bodies::new(functions, app.declarations().to_vec(), vec![program.main])
}

fn write(folder: &str, name: &str, bytes: &[u8]) {
    let has_copies = occurrences(bytes, COPY.as_bytes()) >= 3;
    let is_written = std::fs::write(&format!("{folder}/{name}"), bytes).is_ok();
    println!("{name}: copies {has_copies}, written {is_written}");
}

fn object_of(
    program: &Program,
    index: usize,
    config: Config,
    workers: &mut Vec<Worker>,
    pool: &Pool,
) -> Object {
    let (crates, limits) = (&program.bodies[index..], CompilationConfig::default());
    let compiled = objects::compile(CRATES[index], crates, config, limits, workers, pool);
    compiled.expect("it compiles").object
}

fn link(all: &[Object], pool: &Pool) -> Result<Vec<u8>, BuildError> {
    let limits = CompilationConfig::default();
    let main = ItemId::root("app").child("main");
    let needed = link_prune::prune(all, vec![main], pool);
    Ok(link_program(needed, "app", limits, runtime_config(), pool)?.to_vec())
}

/// How many declarations lead to one of the copies.
fn declared(object: &Object) -> usize {
    let (mut copies, mut markers) = (Vec::new(), Vec::new());
    for batch in object.batches() {
        for it in batch.definitions() {
            match it.symbol() {
                Symbol::Thunk(id) if it.declaration().name().as_str().starts_with(COPY) => {
                    copies.push(declaration_of_copy(id));
                }
                Symbol::Static(id) => markers.push(id),
                _ => {}
            }
        }
    }
    copies.retain(|id| markers.contains(id));
    copies.len()
}

fn without_thunks(object: &Object) -> Object {
    let mut kept = Vec::new();
    for batch in object.batches() {
        for it in batch.definitions() {
            let is_thunk = matches!(it.symbol(), Symbol::Thunk(_));
            if !is_thunk || !it.declaration().name().as_str().starts_with(COPY) {
                kept.push(it.clone());
            }
        }
    }
    Object::new(kept, object.imports().to_vec())
}

fn is_refused(program: &Program, workers: &mut Vec<Worker>, pool: &Pool) -> bool {
    let (crates, limits) = (program.bodies.as_slice(), CompilationConfig::default());
    let rewrite = rewrite_crate(program.crates[0], crates, limits, budget(), pool);
    let rewrite = rewrite.expect("it is rewritten");
    let pieces = compile_crate_noting(crates, &rewrite, true, &mut Vec::new(), workers, pool);
    let pieces = pieces.expect("it compiles").into_vec();
    let linked = link_pieces(pieces, program.main, limits, runtime_config(), pool);
    matches!(linked, Err(BuildError::UnusableCopy(_)))
}
