// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a part's code may assume of the rest of the program. None of it needs to be trusted.

use base::{ItemId, Name};
use codegen::{Declarations, Header, Named, Unit, Usable, without_body};
use limits::CompilationConfig;
use mir::{PackedDeclaration, PackedFunction};
use mir_library::Bodies;
use pool::Pool;
use std::collections::HashMap;
use std::sync::Arc;

#[derive(Drop)]
pub struct Context {
    pub(crate) declarations: Declarations,
    headers: HashMap<u64, Header>,
    pub(crate) copies: Arc<Usable>,
}

impl Context {
    /// Lets recipes lead to these copies. Only a link that has their descriptions takes such code.
    pub fn use_copies(&mut self, copies: Usable) {
        self.copies = Arc::new(copies);
    }

    pub(crate) fn header(&self, id: ItemId) -> Option<&Header> {
        self.headers.get(&id.to_bits())
    }
}

pub fn of_units(units: &[Unit], limits: CompilationConfig, pool: &Pool) -> Context {
    let mut declarations = Vec::new();
    'declaring: for unit in units {
        add_each(unit.declarations(), &mut declarations);
    }

    let mut context = new(&declarations, limits, pool);
    'defining: for unit in units {
        'functions: for named in unit.functions() {
            add_header(&mut context, named.id(), named.name(), named.item());
        }
    }
    context
}

pub fn of_bodies(crates: &[Bodies], limits: CompilationConfig, pool: &Pool) -> Context {
    let mut copies = Vec::new();
    'declaring: for bodies in crates {
        'declarations: for it in bodies.declarations() {
            copies.push(Named::new(it.id, it.name.clone(), it.declaration.clone()));
        }
    }
    let mut declarations = Vec::new();
    add_each(&copies, &mut declarations);

    let mut context = new(&declarations, limits, pool);
    'defining: for bodies in crates {
        'functions: for it in bodies.functions() {
            if let Some(function) = it.signature() {
                add_header(&mut context, it.id, &it.name, function);
            }
        }
    }
    context
}

pub fn new(
    declarations: &[&Named<PackedDeclaration>],
    limits: CompilationConfig,
    pool: &Pool,
) -> Context {
    Context {
        declarations: Declarations::new(declarations, limits, pool),
        headers: HashMap::new(),
        copies: Arc::new(Usable::none()),
    }
}

fn add_each<'a>(
    declarations: &'a [Named<PackedDeclaration>],
    all: &mut Vec<&'a Named<PackedDeclaration>>,
) {
    for named in declarations {
        all.push(named);
    }
}

/// Only a generic function's callers need its header.
pub fn add_header(context: &mut Context, id: ItemId, name: &Name, function: &PackedFunction) {
    if function.get().generics.parameter_count == 0 {
        return;
    }
    let named = Named::new(id, name.clone(), without_body(function));
    let mut items = &context.declarations;
    if let Ok(header) = Header::new(named, &mut items) {
        context.headers.insert(id.to_bits(), header);
    }
}
