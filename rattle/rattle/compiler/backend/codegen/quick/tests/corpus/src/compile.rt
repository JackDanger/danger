// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Compiles each function of a program, and adds up what comes out.

use base::{ItemId, Name};
use flat::Backend;
use layout::{ItemMap, Layouts};
use limits::CompilationConfig;
use mir::Generics;
use object::Code;
use specializer::{
    DEFAULT_FUEL, Declared, Defined, Hint, Library, Policy, Session, Shelf, Written,
};
use test_programs::Program;
use x64_backend::{Signature, Signatures};

/// All but the first are over the functions that were compiled.
#[derive(Clone, Copy)]
pub struct Totals {
    pub tried: u64,
    pub compiled: u64,
    pub hidden: u64,
    pub bytes: u64,
    pub checksum: u64,
}

impl Totals {
    pub const NONE: Totals = Totals {
        tried: 0,
        compiled: 0,
        hidden: 0,
        bytes: 0,
        checksum: 0,
    };

    fn add(&mut self, code: &Code, hidden: u32) {
        self.compiled += 1;
        self.hidden += hidden as u64;
        self.bytes += code.bytes().len() as u64;
        for &byte in code.bytes() {
            self.checksum = (self.checksum ^ byte as u64).wrapping_mul(0x0000_0100_0000_01B3);
        }
    }
}

/// Generic functions don't count.
pub fn from_mir(program: &Program, totals: &mut Totals) {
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

    let mut backend = Backend::new();
    for (id, packed) in &program.functions {
        let function = packed.get();
        let layouts = layouts(&function.generics, &items);
        totals.tried += (function.generics.parameter_count == 0) as u64;
        if let Some(it) = backend.compile(*id, &function, &layouts, &signatures) {
            totals.add(&it.code, backend.hidden_objects());
        }
    }
}

/// The functions that aren't generic, and the instances that they call.
pub fn from_code(program: &Program, seed: u64, totals: &mut Totals) {
    let (name, mut shelf) = (Name::new("item"), Shelf::new());
    for (id, declaration) in &program.declarations {
        shelf.declare(
            *id,
            Declared {
                name: &name,
                declaration,
            },
        );
    }
    for (id, function) in &program.functions {
        let hints = [Hint::Inline, Hint::Never, Hint::Unmarked];
        shelf.define(
            *id,
            Defined {
                name: &name,
                header: None,
                body: Some(function),
                hint: hints[((seed / 7 + id.to_bits()) % 3) as usize],
                is_generic: function.get().generics.parameter_count > 0,
            },
        );
    }

    let library = Library::new(&shelf, Vec::new(), CompilationConfig::default());
    let (root, policy) = (ItemId::root("corpus"), Policy::new(DEFAULT_FUEL));
    let mut session = Session::new(root, &library, policy);
    let mut backend = Backend::new();
    for (id, function) in &program.functions {
        if function.get().generics.parameter_count > 0 {
            continue;
        }
        if let Ok(mut written) = session.function(*id) {
            add_code(&mut backend, &mut written, totals);
        }
        while session.next_instance().is_some() {
            if let Ok(mut written) = session.write() {
                add_code(&mut backend, &mut written, totals);
            }
        }
    }
}

fn add_code(backend: &mut Backend, written: &mut Written<'_, '_>, totals: &mut Totals) {
    totals.tried += 1;
    if let Some(it) = backend.compile_code(written) {
        totals.add(&it, backend.hidden_objects());
    }
}

fn layouts<'a>(generics: &Generics<'_>, mut items: &'a ItemMap) -> Layouts<'a> {
    Layouts::new(generics, &mut items).expect("every item is there")
}
