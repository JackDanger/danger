// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The steps of a build whose crates are compiled apart.

use base::ItemId;
use codegen::BuildError;
use limits::CompilationConfig;
use pool::Pool;
use specializer::{Library, Shelf};
use specializer_programs::Program;
use specializing::{
    Linked, Part, compile_crate, compile_rest, executable_for, link_parts, shelf_of,
};

/// One for each crate, in their order, and then the rest.
pub fn parts_of(program: &Program, fuel: u32, pool: &Pool) -> Result<Vec<Part>, BuildError> {
    let mut shelves = Vec::new();
    for unit in program.units.chunks(1) {
        shelves.push(shelf_of(unit, &program.hints));
    }

    let mut parts = Vec::new();
    for (index, own) in shelves.iter().enumerate() {
        let library = Library::new(
            own,
            shelves.iter().skip(index + 1).collect(),
            CompilationConfig::default(),
        );
        let id = ItemId::root(&format!("crate {}", index));
        let main = (index == 0).then_some(program.main);
        parts.push(compile_crate(id, main, &library, fuel, pool)?);
    }

    let nothing = Shelf::new();
    let library = Library::new(
        &nothing,
        shelves.iter().collect(),
        CompilationConfig::default(),
    );
    let rest = compile_rest(program.main, &library, &parts, fuel, pool)?;
    parts.push(rest);
    Ok(parts)
}

pub fn link(program: &Program, fuel: u32, pool: &Pool) -> Result<Linked, BuildError> {
    let parts = parts_of(program, fuel, pool)?;
    let config = codegen::runtime_config();
    link_parts(
        parts,
        program.main,
        CompilationConfig::default(),
        config,
        pool,
    )
}

pub fn build(program: &Program, fuel: u32, pool: &Pool) -> Result<Vec<u8>, BuildError> {
    let linked = link(program, fuel, pool)?;
    Ok(executable_for(
        &program.units,
        program.main,
        CompilationConfig::default(),
        &linked,
    )?
    .to_vec())
}
