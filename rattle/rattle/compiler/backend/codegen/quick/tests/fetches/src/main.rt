// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Builds a program that uses each retried `fetch`, with and without fuel, into the folder that the
//! argument names. `runs` says that each has to end as the interpreter does.

use base::ItemId;
use codegen::{Declarations, Header, Neighbors, Unit};
use interpreter::{Options, Outcome};
use limits::CompilationConfig;
use pool::Pool;
use specializer::{DEFAULT_FUEL, Policy};
use whole_programs::{Program, fetches};

/// What a crate with none below it sees.
#[derive(Drop)]
struct Alone(Declarations);

impl Neighbors for Alone {
    fn declarations(&self) -> &Declarations {
        &self.0
    }

    fn callees(&self, _unit: &Unit) -> &[ItemId] {
        &[]
    }

    fn header(&self, _id: ItemId) -> Option<&Header> {
        None
    }
}

fn main() {
    let pool = Pool::new(1);
    let Some(program) = fetches(&pool) else {
        return println!("not compiled");
    };
    println!("interpreted: {:?}", interpret(&program));
    println!("one pass: {}", save("one-pass", one_pass(&program, &pool)));
    for (name, fuel) in [("usual", DEFAULT_FUEL), ("shared", 0)] {
        println!("{}: {}", name, save(name, with_fuel(&program, fuel, &pool)));
    }
}

fn interpret(program: &Program) -> Option<u128> {
    let mut loaded = interpreter::Program::new(CompilationConfig::default());
    for unit in &program.units {
        for it in unit.functions() {
            loaded.add_function(it.id(), it.name().as_str(), it.item().clone());
        }
        for it in unit.declarations() {
            loaded.add_declaration(it.id(), it.item().clone());
        }
    }
    match loaded.run(program.main, &[], &Options::new()).outcome() {
        Outcome::Returned(status) => Some(status),
        _ => None,
    }
}

fn one_pass(program: &Program, pool: &Pool) -> Option<Vec<u8>> {
    let (limits, units) = (CompilationConfig::default(), program.units.as_slice());
    let (unit, mut declared) = (units.first()?, Vec::new());
    for it in unit.declarations() {
        declared.push(it);
    }
    let alone = Alone(Declarations::new(&declared, limits, pool));
    let piece = codegen::compile_piece(unit, &alone).ok()?;
    let config = codegen::runtime_config();
    let linked = codegen::link_pieces(vec![piece], program.main, limits, config, pool).ok()?;
    let bytes = codegen::executable_for(units, program.main, limits, &linked).ok()?;
    Some(bytes.to_vec())
}

/// No function may be left to the one-pass backend.
fn with_fuel(program: &Program, fuel: u32, pool: &Pool) -> Option<Vec<u8>> {
    let built = specializing::build(
        &program.units,
        &[],
        &[],
        program.main,
        Policy::with_exposed(fuel),
        CompilationConfig::default(),
        codegen::runtime_config(),
        pool,
    )
    .ok()?;
    eprintln!(
        "left to one pass: {}, from code: {}",
        built.one_pass.len(),
        built.direct
    );
    built.one_pass.is_empty().then(|| built.bytes.to_vec())
}

fn save(file: &str, bytes: Option<Vec<u8>>) -> bool {
    let (Some(folder), Some(bytes)) = (std::env::args().nth(1), bytes) else {
        return false;
    };
    std::fs::write(&format!("{}/{}", folder, file), &bytes).is_ok()
}
