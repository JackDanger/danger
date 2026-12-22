// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Builds programs that have thread locals, into the folder that the argument names. `runs` says
//! how each has to end. It also checks how a summary names a thread local.

use base::ItemId;
use limits::CompilationConfig;
use mir::{Declaration, FunctionRef, PackedFunction, Rvalue, Statement};
use pool::Pool;
use specializer::{DEFAULT_FUEL, Library, Policy, Session};
use specializer_programs::{Program, with_thread_locals};

fn main() {
    let pool = Pool::new(2);
    for program in &with_thread_locals() {
        for (name, fuel) in [("usual", DEFAULT_FUEL), ("low", 6), ("shared", 0)] {
            let file = format!("{}-{}", program.name, name);
            println!("{}: {}", file, save(&file, program, fuel, &pool));
        }
        let (taken, called) = count_shown(program);
        println!(
            "{}: a summary takes a thread local: {}",
            program.name,
            taken > 0
        );
        println!("{}: no summary calls one: {}", program.name, called == 0);
    }
}

/// How often the summaries take the address of a thread local, and how often they call one.
fn count_shown(program: &Program) -> (usize, usize) {
    let locals = thread_locals(program);
    let shelf = specializing::shelf_of(&program.units, &program.hints);
    let library = Library::new(&shelf, Vec::new(), CompilationConfig::default());
    let mut session = Session::new(ItemId::root("locals"), &library, Policy::new(DEFAULT_FUEL));
    let mut summaries: Vec<PackedFunction> = Vec::new();
    for &id in library.own_ids() {
        if let Ok(mut written) = session.function(id) {
            summaries.extend(written.summary());
        }
        while session.next_instance().is_some() {
            if let Ok(mut written) = session.write() {
                summaries.extend(written.summary());
            }
        }
    }

    let (mut taken, mut called) = (0, 0);
    for summary in &summaries {
        let mut body = summary.get().body;
        while let Some(statement) = body.next() {
            match statement {
                Statement::Assign(_, Rvalue::ThreadLocalPointer(_)) => taken += 1,
                Statement::Call(_, FunctionRef::Function(id, _), _) if locals.contains(&id) => {
                    called += 1;
                }
                _ => {}
            }
        }
    }
    (taken, called)
}

fn thread_locals(program: &Program) -> Vec<ItemId> {
    let mut found = Vec::new();
    for unit in &program.units {
        for it in unit.declarations() {
            if let Declaration::ThreadLocal(_) = it.item().get() {
                found.push(it.id());
            }
        }
    }
    found
}

/// With no second try.
fn save(file: &str, program: &Program, fuel: u32, pool: &Pool) -> bool {
    let (units, hints, config) = (&program.units, &program.hints, codegen::runtime_config());
    let Some(folder) = std::env::args().nth(1) else {
        return false;
    };
    match specializing::build(
        units,
        hints,
        &[],
        program.main,
        Policy::with_exposed(fuel),
        CompilationConfig::default(),
        config,
        pool,
    ) {
        Ok(built) => std::fs::write(&format!("{}/{}", folder, file), &built.bytes.to_vec()).is_ok(),
        Err(error) => {
            eprintln!("{}: {:?}", file, error);
            false
        }
    }
}
