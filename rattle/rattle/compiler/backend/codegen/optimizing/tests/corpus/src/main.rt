// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks that O3 compiles nearly all of some generated programs, and that its code stays small.

mod aborts;
mod generator;
mod items;
mod kernels;
mod memory;
mod operators;
mod optimized;
mod program;
mod random;
mod scalars;
mod statements;
mod statics;
mod types;
mod values;
mod vectors;

use base::ItemId;
use layout::{ItemMap, Layouts};
use limits::CompilationConfig;
use mir::{Function, Generics};
use o3::{Options, Tables};
use optimized::FIRST_O3_SEED;
use program::Program;
use x64_backend::{Signature, Signatures};

const PROGRAMS: u64 = 24;

const LEAST_COMPILED: u64 = 2580;

const LEAST_SHARED: u64 = 870;

const MOST_INSTANTIATING: u64 = 1340;

const MOST_BYTES: u64 = 2250000;

/// Over the functions that O3 compiled.
#[derive(Clone, Copy)]
struct Totals {
    compiled: u64,
    shared: u64,
    instantiating: u64,
    bytes: u64,
    checksum: u64,
}

fn main() {
    let tables: &mut Tables = zeroed();
    let mut totals = Totals {
        compiled: 0,
        shared: 0,
        instantiating: 0,
        bytes: 0,
        checksum: 0,
    };
    for seed in FIRST_O3_SEED..FIRST_O3_SEED + PROGRAMS {
        add_program(&items::generate(seed), tables, &mut totals);
    }

    eprintln!("checksum {:x}", totals.checksum);
    at_least("compiled", totals.compiled, LEAST_COMPILED);
    at_least("shared", totals.shared, LEAST_SHARED);
    at_most("instantiating", totals.instantiating, MOST_INSTANTIATING);
    at_most("bytes", totals.bytes, MOST_BYTES);
}

fn at_least(name: &str, found: u64, bound: u64) {
    eprintln!("{} {}", name, found);
    println!("{} is at least {}: {}", name, bound, found >= bound);
}

fn at_most(name: &str, found: u64, bound: u64) {
    eprintln!("{} {}", name, found);
    println!("{} is at most {}: {}", name, bound, found <= bound);
}

fn add_program(program: &Program, tables: &mut Tables, totals: &mut Totals) {
    let mut items = ItemMap::new(CompilationConfig::default());
    for (id, declaration) in &program.declarations {
        items.insert(*id, &declaration.get());
    }

    let mut owned = Vec::new();
    for (id, packed) in &program.functions {
        let function = packed.get();
        let layouts = layouts(&function.generics, &items);
        let parameters = function.parameters.clone();
        owned.push((*id, Signature::new(parameters, function.result, &layouts)));
    }
    let mut signatures = Signatures::new();
    for (id, signature) in &owned {
        signatures.insert(*id, signature);
    }

    for (id, packed) in &program.functions {
        let function = packed.get();
        let layouts = layouts(&function.generics, &items);
        add(*id, &function, &layouts, &signatures, tables, totals);
    }
}

fn add<'a>(
    id: ItemId,
    function: &'a Function<'a>,
    layouts: &'a Layouts<'a>,
    signatures: &'a Signatures<'a>,
    tables: &mut Tables,
    totals: &mut Totals,
) {
    let result = o3::compile(id, function, layouts, signatures, Options::usual(), tables);
    let compiled = match result {
        Ok(compiled) => compiled,
        Err(reason) => {
            eprintln!("{} declined {:?}", id.to_bits(), reason);
            return;
        }
    };

    totals.compiled += 1;
    totals.shared += (function.generics.parameter_count > 0) as u64;
    totals.instantiating += compiled.slots.has_steps() as u64;
    totals.bytes += compiled.code.bytes().len() as u64;
    for &byte in compiled.code.bytes() {
        totals.checksum = (totals.checksum ^ byte as u64).wrapping_mul(0x0000_0100_0000_01B3);
    }
}

fn layouts<'a>(generics: &Generics<'_>, mut items: &'a ItemMap) -> Layouts<'a> {
    Layouts::new(generics, &mut items).expect("every item is there")
}

fn zeroed() -> &'static mut Tables {
    Box::leak(Box::new(
        o3_worker::zeroed::tables().expect("room for the tables"),
    ))
}
