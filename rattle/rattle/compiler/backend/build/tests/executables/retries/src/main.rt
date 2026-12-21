// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A build that an optimization fails is tried again without it. Here the assembly takes the ids that
//! the new functions would get.

use backend::{Config, DEFAULT_FUEL, GivenUp, Scope, rewrite_crate};
use base::{ItemId, Name};
use codegen::Named;
use limits::CompilationConfig;
use mir_library::{Bodies, Library};
use o3_worker::Worker;
use object::{Code, Contents, Declaration, Definition, Symbol};
use pool::Pool;
use program_corpus::{Program, budget, exposed, input_of, worker, written};
use specializer::{Policy, Session};

/// New functions take their ids from these.
const WHOLE_PROGRAM: &str = "the whole program";
const FIRST_CRATE: &str = "crate 0";
const LIBRARY: &str = "the library";

const RETURN: u8 = 0xc3;

fn main() {
    let (pool, mut workers) = (Pool::new(1), vec![worker()]);
    let (dev, whole, apart) = (
        Config::dev(DEFAULT_FUEL),
        Config::o3(Scope::WholeProgram),
        Config::o3(Scope::EachCrate),
    );

    let over_library = Config::dev_over_optimized_library(DEFAULT_FUEL);

    let mut alone = exposed(&pool).expect("it compiles");
    let (_, exposed_ids) = copies(&alone);
    for (name, config, ids) in [
        ("dev", dev, exposed_ids.clone()),
        ("over the library", over_library, exposed_ids),
        ("whole O3", whole, instances(&alone, WHOLE_PROGRAM, &pool)),
        ("apart O3", apart, instances(&alone, FIRST_CRATE, &pool)),
    ] {
        report(name, &alone, config, &[], &mut workers, &pool);
        report(
            &format!("{name}, clashing"),
            &alone,
            config,
            &ids,
            &mut workers,
            &pool,
        );
    }

    // Only the link sees this clash.
    let mut thunks = Vec::new();
    for id in instances(&alone, WHOLE_PROGRAM, &pool) {
        let declaration = Declaration::new(Symbol::Thunk(id), Name::new("thunk"), Vec::new());
        let code = Code::checked(&[RETURN], Vec::new()).expect("it has no relocation");
        thunks.push(Definition::new(declaration, Contents::Code(code)));
    }
    build(
        "whole O3, clashing thunks",
        &alone,
        whole,
        &thunks,
        &mut workers,
        &pool,
    );

    // Its atomics never become plain, so they aren't to blame.
    let programs = written(&pool);
    let threads = programs
        .iter()
        .find(|it| it.name.as_str() == "counter")
        .expect("it compiles");
    let ids = instances(threads, WHOLE_PROGRAM, &pool);
    report(
        "whole O3, clashing, with threads",
        threads,
        whole,
        &ids,
        &mut workers,
        &pool,
    );

    let (called_ids, _) = copies(threads);
    report(
        "dev, clashing with a call",
        threads,
        dev,
        &called_ids,
        &mut workers,
        &pool,
    );

    let library_ids = instances_in(&threads.bodies[1..], LIBRARY, &pool);
    report(
        "over the library, clashing with its copies",
        threads,
        over_library,
        &library_ids,
        &mut workers,
        &pool,
    );

    alone.main = ItemId::root("missing");
    for (name, config) in [
        ("baseline", Config::baseline()),
        ("dev", dev),
        ("whole O3", whole),
    ] {
        report(
            &format!("{name}, with no main"),
            &alone,
            config,
            &[],
            &mut workers,
            &pool,
        );
    }
}

fn report(
    name: &str,
    program: &Program,
    config: Config,
    taken: &[ItemId],
    workers: &mut Vec<Worker>,
    pool: &Pool,
) {
    let mut routines = Vec::new();
    for &id in taken {
        routines.push(Named::new(id, Name::new("routine"), vec![RETURN]));
    }
    let assembly = x64_assembly::define_all(&routines).expect("each has code");
    build(name, program, config, &assembly, workers, pool);
}

fn build(
    name: &str,
    program: &Program,
    config: Config,
    assembly: &[Definition],
    workers: &mut Vec<Worker>,
    pool: &Pool,
) {
    let input = backend::Program {
        assembly,
        ..input_of(program)
    };

    let Ok(built) = backend::build(input, config, workers, pool) else {
        return println!("{name}: not built");
    };
    print!("{name}: built");
    for retry in &built.retries {
        match retry.without {
            GivenUp::ExposedCopies => print!(", without exposed copies"),
            GivenUp::Copies => print!(", without copies"),
            GivenUp::Specializing => print!(", without specializing"),
            GivenUp::UsedCopies => print!(", without used copies"),
            GivenUp::EmptyStatics => print!(", without empty statics"),
            GivenUp::PlainAtomics => print!(", without plain atomics"),
            GivenUp::Rewrites => print!(", without rewrites"),
            GivenUp::OptimizedLibrary => print!(", without an optimized library"),
        }
    }
    println!();
}

/// The copies that the program calls in a dev build, and those that it exposes.
fn copies(program: &Program) -> (Vec<ItemId>, Vec<ItemId>) {
    let shelf = specializing::shelf_of(&program.units, &[]);
    let library = specializer::Library::new(&shelf, Vec::new(), CompilationConfig::default());
    let policy = Policy::with_exposed(DEFAULT_FUEL);
    let mut session = Session::new(ItemId::root(WHOLE_PROGRAM), &library, policy);

    let (mut called, mut exposed) = (Vec::new(), Vec::new());
    for &id in library.own_ids() {
        if let Ok(mut written) = session.function(id) {
            // Packing a function lists the copies that it calls.
            written.pack();
        }
        while let Some(copy) = session.next_instance() {
            called.push(copy.id);
        }
        while let Some(copy) = session.next_exposed() {
            exposed.push(copy.id);
        }
    }
    (called, exposed)
}

/// The functions that the MIR optimizer adds to the first crate.
fn instances(program: &Program, owner: &str, pool: &Pool) -> Vec<ItemId> {
    instances_in(&program.bodies, owner, pool)
}

fn instances_in(crates: &[Bodies], owner: &str, pool: &Pool) -> Vec<ItemId> {
    let limits = CompilationConfig::default();
    let rewrite = rewrite_crate(ItemId::root(owner), crates, limits, budget(), pool).expect(
        "a crate",
    );
    let library = Library::new(crates, limits);

    let mut ids = Vec::new();
    for it in rewrite.changed() {
        if library.find(it.id()).is_none() {
            ids.push(it.id());
        }
    }
    ids
}
