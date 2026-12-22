// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A crate's own items, and those of other crates that it can see.

use crate::bodies::{Bodies, Declared, Defined, Source};
use crate::declarations::Declarations;
use base::ItemId;
use codegen::Named;
use limits::CompilationConfig;
use std::collections::HashMap;

#[derive(Drop)]
pub struct Library<'l> {
    index: Index<'l>,
}

#[derive(Drop)]
struct Index<'l> {
    declarations: Declarations,
    functions: HashMap<u64, &'l Defined>,
    declared: HashMap<u64, &'l Declared>,
}

/// A borrowed library, with one lifetime for all of it.
#[derive(Clone, Copy)]
pub struct Lent<'l> {
    index: &'l Index<'l>,
}

impl<'l> Library<'l> {
    /// Takes the crate itself and every crate below it, in any order.
    pub fn new(crates: &'l [Bodies], limits: CompilationConfig) -> Self {
        let mut index = Index {
            declarations: Declarations::new(limits),
            functions: HashMap::new(),
            declared: HashMap::new(),
        };
        for bodies in crates {
            add(&mut index, bodies);
        }
        Library { index }
    }

    /// The same with no declarations, for a caller that looks up only functions.
    pub fn of_functions(crates: &'l [Bodies], limits: CompilationConfig) -> Self {
        let mut index = Index {
            declarations: Declarations::new(limits),
            functions: HashMap::new(),
            declared: HashMap::new(),
        };
        for bodies in crates {
            add_functions(&mut index, bodies);
        }
        Library { index }
    }

    pub fn lend<'a>(&'a self) -> Lent<'a> {
        Lent { index: &self.index }
    }

    #[total]
    pub fn declarations(&self) -> &Declarations {
        &self.index.declarations
    }

    pub fn function(&self, id: ItemId) -> Option<&Defined> {
        self.lend().function(id)
    }

    pub fn declaration(&self, id: ItemId) -> Option<&Declared> {
        self.lend().declaration(id)
    }

    pub fn find(&self, id: ItemId) -> Option<&Source> {
        self.lend().find(id)
    }
}

impl<'l> Lent<'l> {
    ghost { from Rattle.mir_library.specs.Functions use has_function };
    ghost { from RattleLanguage.Options use is_some };

    #[total]
    pub fn declarations(self) -> &'l Declarations {
        let index = self.index;
        &index.declarations
    }

    pub fn function(self, id: ItemId) -> Option<&'l Defined>
        ensures { is_some result ≡ has_function self id }
    {
        Some(*self.index.functions.get(&id.to_bits())?)
    }

    pub fn declaration(self, id: ItemId) -> Option<&'l Declared> {
        Some(*self.index.declared.get(&id.to_bits())?)
    }

    pub fn find(self, id: ItemId) -> Option<&'l Source> {
        self.function(id)?.source.as_ref()
    }
}

fn add_functions<'l>(index: &mut Index<'l>, bodies: &'l Bodies) {
    for function in bodies.functions() {
        index.functions.insert(function.id.to_bits(), function);
    }
}

fn add<'l>(index: &mut Index<'l>, bodies: &'l Bodies) {
    add_functions(index, bodies);
    for declared in bodies.declarations() {
        let (name, declaration) = (declared.name.clone(), declared.declaration.clone());
        index
            .declarations
            .insert(Named::new(declared.id, name, declaration));
        index.declared.insert(declared.id.to_bits(), declared);
    }
}
