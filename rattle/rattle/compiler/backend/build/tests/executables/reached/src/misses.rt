// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Leaves out each reached item in turn, as if the walk had missed it. What isn't refused stays out,
//! so the last executable lacks all of those, and has to run as before.

use crate::{bytes_of, compile, exports_of, importing, stored, top};
use base::ItemId;
use codegen::BuildError;
use limits::CompilationConfig;
use mir_library::{Bodies, load_reached};
use object::Object;
use objects::{Compiled, DEFAULT_FUEL, Policy};
use pool::Pool;
use whole_programs::Program;

pub fn report(program: &Program, folder: &str, pool: &Pool) {
    let exports = exports_of(program);
    let mut objects = lower_objects(program, &exports, pool);
    let mut kept = load_reached(&top(program), &stored(&exports)).expect("sound files");
    let mut code = code_of(&compile(program, &exports, pool).expect("code"), pool);

    let mut ids: Vec<ItemId> = kept.declarations().iter().map(|it| it.id).collect();
    ids.extend(kept.functions().iter().map(|it| it.id));
    let (mut missing, mut undeclared, mut other, mut shared) = (0usize, 0usize, 0usize, 0usize);
    for id in ids {
        let mut fewer = vec![without(&kept, id)];
        match build(program, &fewer, &mut objects, pool) {
            Err(BuildError::Missing(named)) if named == id => missing += 1,
            Err(BuildError::Link(link::Error::UnknownTarget(..))) => undeclared += 1,
            Err(_) => other += 1,
            Ok((bytes, _)) => {
                shared += (bytes != code) as usize;
                (kept, code) = (fewer.pop().expect("one"), bytes);
            }
        }
    }
    println!("  fuel refuses some: {}", missing > 0);
    println!("  the linker refuses some: {}", undeclared > 0);
    println!("  nothing else fails: {}", other == 0);
    println!("  some calls stay shared: {}", shared > 0);

    let (_, executable) = build(program, &[kept], &mut objects, pool).expect("an executable");
    let path = format!("{}/{}-missed", folder, program.name);
    println!("  written: {}", std::fs::write(&path, &executable).is_ok());
}

/// Gives the top crate's code, and the executable.
fn build(
    program: &Program,
    below: &[Bodies],
    lower: &mut Vec<Object>,
    pool: &Pool,
) -> Result<(Vec<u8>, Vec<u8>), BuildError> {
    let object = compile(program, below, pool)?;
    let code = code_of(&object, pool);

    lower.push(object);
    let needed = link_prune::prune(lower, vec![program.main], pool);
    lower.pop();
    let linked = codegen::link_program(
        needed,
        "app",
        CompilationConfig::default(),
        codegen::runtime_config(),
        pool,
    )?;
    Ok((code, linked.to_vec()))
}

/// Leaving out a declaration always changes the imports.
fn code_of(object: &Object, pool: &Pool) -> Vec<u8> {
    bytes_of(&importing(object, |_| false), pool)
}

fn without(all: &Bodies, id: ItemId) -> Bodies {
    let (mut functions, mut declarations) = (all.functions().to_vec(), all.declarations().to_vec());
    functions.retain(|it| it.id != id);
    declarations.retain(|it| it.id != id);
    Bodies::with_foreign(functions, declarations, Vec::new(), all.foreign().to_vec()).with_linked(
        all.linked().to_vec(),
    )
}

fn lower_objects(program: &Program, exports: &[Bodies], pool: &Pool) -> Vec<Object> {
    let mut objects = Vec::new();
    for position in 1..program.bodies.len() {
        let Compiled { object, .. } = objects::specialize(
            &format!("below{position}"),
            &program.bodies[position],
            &exports[position..],
            Policy::new(DEFAULT_FUEL),
            CompilationConfig::default(),
            pool,
        )
        .expect("code");
        objects.push(object);
    }
    objects
}
