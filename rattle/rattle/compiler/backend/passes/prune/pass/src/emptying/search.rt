// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The search for what is used. `check` confirms what it finds.

use crate::emptying::{Selected, fields, key};
use crate::names::{add_declaration, add_function, add_terms};
use crate::walk::{Item, Waiting, add_statics, index, take_next};
use base::ItemId;
use codegen::Unit;
use limits::NAMED_ITEMS_PER_TASK;
use mir::{
    AllStatements, Declaration, FunctionRef, Impl, PackedDeclaration, PackedFunction, Rvalue,
    Statement, VectorOp,
};
use pool::Pool;
use std::collections::HashMap;

#[derive(Drop)]
struct Search {
    names: Vec<ItemId>,
    selected: Selected,
    /// The methods of used impls that nothing has selected yet.
    offered: HashMap<u64, Vec<ItemId>>,
}

/// The items that aren't used, and the selections. `None` if all are used, or an id is used twice.
#[partial]
#[never_panics]
pub(crate) fn find_used<'u>(
    units: &'u [Unit],
    main: ItemId,
    others: &[ItemId],
    pool: &Pool,
) -> Option<(Waiting<'u>, Selected)> {
    let mut waiting = index(units).ok()?;
    let mut search = Search {
        names: others.to_vec(),
        selected: HashMap::new(),
        offered: HashMap::new(),
    };
    search.names.push(main);
    for unit in units {
        add_statics(unit, &mut search.names);
    }

    let alone = pool.alone();
    while !search.names.is_empty() {
        let reached = search.take_functions(&mut waiting);
        let pool = if reached.len() < NAMED_ITEMS_PER_TASK {
            &alone
        } else {
            pool
        };
        for read in pool.map(&reached, |it: &&PackedFunction| read_one(it)) {
            search.take(read);
        }
    }
    if waiting.is_empty() {
        return None;
    }
    Some((waiting, search.selected))
}

impl Search {
    /// Follows the names through declarations, and gives the functions that they lead to.
    fn take_functions<'u>(&mut self, waiting: &mut Waiting<'u>) -> Vec<&'u PackedFunction> {
        let mut functions = Vec::new();
        for _ in 0..=waiting.len() {
            match take_next(waiting, &mut self.names) {
                Some((_, Item::Function(it))) => functions.push(it),
                Some((_, Item::Declaration(it))) => self.follow(it),
                None => break,
            }
        }
        functions
    }

    fn follow(&mut self, declaration: &PackedDeclaration) {
        match declaration.get() {
            Declaration::Impl(it) => self.offer(it),
            Declaration::Type(it) => if let Some(mut names) = fields::names(it) {
                self.names.append(&mut names);
            },
            other => add_declaration(other, &mut self.names),
        }
    }

    fn offer(&mut self, it: Impl<'_>) {
        add_terms(it.generics.terms, &mut self.names);
        let mut index = 0u32;
        for method in it.methods {
            let key = key(it.trait_id, index);
            if self.selected.contains_key(&key) {
                self.names.push(method.function);
            } else {
                let mut methods = self.offered.remove(&key).unwrap_or(Vec::new());
                methods.push(method.function);
                self.offered.insert(key, methods);
            }
            index = index.wrapping_add(1);
        }
    }

    fn take(&mut self, mut read: Read) {
        self.names.append(&mut read.names);
        for key in read.keys {
            self.selected.insert(key, true);
            if let Some(mut methods) = self.offered.remove(&key) {
                self.names.append(&mut methods);
            }
        }
    }
}

/// What a function names and selects.
#[derive(Drop)]
struct Read {
    names: Vec<ItemId>,
    keys: Vec<u64>,
}

fn read_one(function: &PackedFunction) -> Read {
    let (mut names, mut keys) = (Vec::new(), Vec::new());
    add_function(function.get(), &mut names);
    for statement in AllStatements::new(function.get().body) {
        match statement {
            Statement::Call(_, callee, _)
            | Statement::Assign(_, Rvalue::FunctionPointer(callee))
            | Statement::Vector(_, VectorOp::EachLane(Rvalue::FunctionPointer(callee)))
            | Statement::Vector(_, VectorOp::AllOnesIf(Rvalue::FunctionPointer(callee))) => {
                if let FunctionRef::Method(_, trait_id, index, _) = callee {
                    keys.push(key(trait_id, index));
                }
            }
            _ => {}
        }
    }
    Read { names, keys }
}
