// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Specializes unaligned loads and stores, and builds them into the folder that the argument names. `runs` says
//! how each executable has to end.

mod program;

use base::ItemId;
use codegen::Unit;
use limits::CompilationConfig;
use mir::{FunctionRef, PackedFunction, Preorder, Statement};
use pool::Pool;
use program::id;
use specializer::{DEFAULT_FUEL, Hint, Library, Policy, Session, Shelf, Written};

/// All calls and generic ones, and whether `flat` compiles the rows.
type Measure = ((usize, usize), bool);

fn main() {
    let units = [program::program()];
    let hints = [
        (id("read"), Hint::Inline),
        (id("write"), Hint::Inline),
        (id("word"), Hint::Never),
        (id("copy"), Hint::Never),
        (id("last"), Hint::Never),
        (id("last_here"), Hint::Never),
    ];
    for name in ["word", "last", "last_here", "copy"] {
        match written(name, &units, &hints) {
            Some(((calls, generic), is_direct)) => {
                println!("{name}: {calls} calls, {generic} generic, from its rows: {is_direct}")
            }
            None => println!("{name}: left as it is"),
        }
    }
    for (name, fuel) in [("usual", DEFAULT_FUEL), ("shared", 0)] {
        println!("{}: {}", name, save(name, &units, &hints, fuel));
    }
}

fn written(name: &str, units: &[Unit], hints: &[(ItemId, Hint)]) -> Option<Measure> {
    in_shelf(name, &specializing::shelf_of(units, hints))
}

fn in_shelf<'s, 'a>(name: &str, shelf: &'s Shelf<'a>) -> Option<Measure> {
    let library = Library::new(shelf, Vec::new(), CompilationConfig::default());
    in_library(name, &library)
}

fn in_library<'a>(name: &str, library: &'a Library<'a, 'a>) -> Option<Measure> {
    let mut session = Session::new(id("unaligned"), library, Policy::new(DEFAULT_FUEL));
    in_session(name, &mut session)
}

fn in_session(name: &str, session: &mut Session<'_>) -> Option<Measure> {
    match session.function(id(name)) {
        Ok(mut rows) => Some(measure(&mut rows)),
        Err(_) => None,
    }
}

fn measure(rows: &mut Written<'_, '_>) -> Measure {
    let is_direct = flat::Backend::new().compile_code(rows).is_some();
    (calls_in(&rows.pack()), is_direct)
}

fn calls_in(function: &PackedFunction) -> (usize, usize) {
    let (mut calls, mut generic) = (0usize, 0usize);
    let mut walk = Preorder::new(function.get().body, ());
    while let Some((statement, ())) = walk.next() {
        match statement {
            Statement::Call(_, FunctionRef::Function(_, terms), _) => {
                calls = calls.saturating_add(1);
                generic = generic.saturating_add(terms.len().min(1));
            }
            _ => walk.enter(&statement, ()),
        }
    }
    (calls, generic)
}

fn save(file: &str, units: &[Unit], hints: &[(ItemId, Hint)], fuel: u32) -> bool {
    let Some(folder) = std::env::args().nth(1) else {
        return false;
    };
    match specializing::build(
        units,
        hints,
        &[],
        id("main"),
        Policy::with_exposed(fuel),
        CompilationConfig::default(),
        codegen::runtime_config(),
        &Pool::new(2),
    ) {
        Ok(built) => std::fs::write(&format!("{}/{}", folder, file), &built.bytes.to_vec()).is_ok(),
        Err(error) => {
            eprintln!("{}: {:?}", file, error);
            false
        }
    }
}
