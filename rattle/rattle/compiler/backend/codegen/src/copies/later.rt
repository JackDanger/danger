// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A descriptor keeps the code that it is made with. So a copy is still declared at the start if
//! something other than the functions that use it may make its descriptor first.

use crate::copies::last_name;
use crate::recipe::is_scope;
use crate::{Named, Piece, Unit, pointed};
use base::ItemId;
use mir::{
    AllStatements, Declaration, Function, FunctionRef, PackedDeclaration, PackedFunction, Rvalue,
    Statement,
};
use object::{Definition, Symbol};
use std::collections::HashSet;

/// The functions whose descriptors vtables, statics, scopes and generic functions make.
#[derive(Drop)]
pub struct Shared {
    ids: HashSet<u64>,
}

impl Shared {
    #[never_panics]
    pub fn new() -> Self {
        Shared {
            ids: HashSet::new(),
        }
    }

    #[never_panics]
    pub fn add_unit(&mut self, unit: &Unit) {
        'functions: for it in unit.functions() {
            let function = it.item().get();
            if function.generics.parameter_count > 0 {
                self.add_all(&asked_by(&function));
            }
        }
        'declarations: for it in unit.declarations() {
            self.add_declaration(it.item());
        }
    }

    #[never_panics]
    pub fn add_scopes(&mut self, definitions: &[Definition]) {
        'definitions: for it in definitions {
            if !matches!(it.symbol(), Symbol::Recipe(_)) || !is_scope(it) {
                continue;
            }
            'targets: for relocation in it.contents().relocations() {
                if let Symbol::Recipe(id) = relocation.target() {
                    self.ids.insert(id.to_bits());
                }
            }
        }
    }

    #[never_panics]
    pub fn add_declaration(&mut self, declaration: &PackedDeclaration) {
        let mut ids = Vec::new();
        match declaration.get() {
            Declaration::Impl(it) => pointed::add_methods(it.methods, &mut ids),
            Declaration::Static(it) => pointed::add_constant(&it.initial, &mut ids),
            _ => {}
        }
        self.add_all(&ids);
    }

    #[never_panics]
    pub fn add_all(&mut self, ids: &[ItemId]) {
        for id in ids {
            self.ids.insert(id.to_bits());
        }
    }

    /// The copies that these descriptions are of, and that only their users lead to.
    #[never_panics]
    pub(crate) fn add_private(&self, used: &[Named<PackedFunction>], out: &mut HashSet<u64>) {
        for it in used {
            if let Some(FunctionRef::Function(callee, _)) = last_name(it.item().get().body)
                && !self.ids.contains(&callee.to_bits())
            {
                out.insert(it.id().to_bits());
            }
        }
    }

    /// The copies that need no declaration.
    #[never_panics]
    pub fn declared_later(&self, pieces: &[Piece]) -> HashSet<u64> {
        let mut later = HashSet::new();
        for piece in pieces {
            self.add_private(piece.origin().used(), &mut later);
        }
        later
    }
}

/// The generic functions that it calls or points to.
#[never_panics]
pub fn asked_by(function: &Function<'_>) -> Vec<ItemId> {
    let mut ids = Vec::new();
    for statement in AllStatements::new(function.body.clone()) {
        if let Statement::Call(_, FunctionRef::Function(id, arguments), _)
        | Statement::Assign(
            _,
            Rvalue::FunctionPointer(FunctionRef::Function(id, arguments)),
        ) = statement
            && arguments.len() > 0
        {
            ids.push(id);
        }
    }
    ids
}
