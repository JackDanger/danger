// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The same for the proved build, which shares the schedule.

use base::ItemId;
use codegen::{Named, Unit};
use limits::CompilationConfig;
use mir_library::Bodies;
use pool::Pool;
use specializing::Built;

pub fn report(crates: &[&Bodies], fuel: u32, alone: &Pool, pools: &[Pool]) {
    let first = build(crates, fuel, alone);
    let bytes = first.bytes.to_vec();
    let is_same = |pool: &Pool| build(crates, fuel, pool).bytes.to_vec() == bytes;
    println!(
        "  proved: many copies {}, some behind a dyn {}, the same on any number of threads {}",
        first.instances > 100,
        first.declared > 0,
        pools
            .iter()
            .all(|pool| (0..crate::RUNS).all(|_| is_same(pool)))
    );
}

fn build(crates: &[&Bodies], fuel: u32, pool: &Pool) -> Built {
    let (mut units, mut hints) = (Vec::new(), Vec::new());
    for bodies in crates {
        units.push(unit_of(bodies));
        for function in bodies.functions() {
            hints.push((function.id, backend::hint_of(function)));
        }
    }
    specializing::build(
        &units,
        &hints,
        &[],
        ItemId::root("app").child("main"),
        objects::Policy::with_exposed(fuel),
        CompilationConfig::default(),
        codegen::runtime_config(),
        pool,
    )
    .expect("an executable")
}

fn unit_of(bodies: &Bodies) -> Unit {
    let (mut functions, mut declarations) = (Vec::new(), Vec::new());
    for it in bodies.functions() {
        if let Some(source) = &it.source {
            functions.push(Named::new(it.id, it.name.clone(), source.function.clone()));
        }
    }
    for it in bodies.declarations() {
        declarations.push(Named::new(it.id, it.name.clone(), it.declaration.clone()));
    }
    Unit::new(functions, declarations)
}
