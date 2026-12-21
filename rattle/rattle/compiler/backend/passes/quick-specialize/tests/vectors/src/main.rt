// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Specializes code that has vector statements, and builds it into the folder that the argument
//! names. `runs` says how each executable has to end.

mod probe;

use base::ItemId;
use codegen::Unit;
use limits::CompilationConfig;
use mir::{Preorder, Statement};
use pool::Pool;
use probe::{SMALL, id};
use specializer::{DEFAULT_FUEL, Hint, Library, Policy, Session};

fn main() {
    let units = [probe::program()];
    let mut hints: Vec<(ItemId, Hint)> = SMALL.iter().map(|it| (id(it), Hint::Inline)).collect();
    hints.push((id("probe"), Hint::Never));
    hints.push((id("probe_by_trait"), Hint::Never));

    for name in ["probe", "probe_by_trait"] {
        match count_in(name, &units, &hints) {
            Some((calls, steps)) => println!("{}: {} calls, {} vector steps", name, calls, steps),
            None => println!("{}: left as it is", name),
        }
    }
    for (name, fuel) in [("usual", DEFAULT_FUEL), ("shared", 0)] {
        println!("{}: {}", name, save(name, &units, &hints, fuel));
    }
}

fn count_in(name: &str, units: &[Unit], hints: &[(ItemId, Hint)]) -> Option<(usize, usize)> {
    let shelf = specializing::shelf_of(units, hints);
    let library = Library::new(&shelf, Vec::new(), CompilationConfig::default());
    let mut session = Session::new(id("vectors"), &library, Policy::new(DEFAULT_FUEL));
    let packed = session.function(id(name)).ok()?.pack();

    let (mut calls, mut steps) = (0, 0);
    let mut walk = Preorder::new(packed.get().body, ());
    while let Some((statement, ())) = walk.next() {
        match statement {
            Statement::Call(..) => calls += 1,
            Statement::Vector(..) => steps += 1,
            _ => walk.enter(&statement, ()),
        }
    }
    Some((calls, steps))
}

/// With no second try.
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
