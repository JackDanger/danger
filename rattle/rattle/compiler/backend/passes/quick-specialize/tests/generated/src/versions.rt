// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The changed functions of a program, and the instances.

use base::{ItemId, Name};
use limits::CompilationConfig;
use mir::PackedFunction;
use specializer::{Declared, Defined, Hint, Library, Policy, Session, Shelf};
use std::collections::HashMap;
use test_programs::{Fixed, Program};

pub type Made = HashMap<ItemId, PackedFunction>;

#[derive(Clone, Copy)]
pub enum Order {
    Forward,
    /// As two threads might.
    BackwardInHalves,
}

pub fn of(program: &Program, seed: u64, policy: Policy, order: Order) -> Made {
    let name = Name::new("item");
    let shelf = shelf_of(program, seed, &name);
    let library = Library::new(&shelf, Vec::new(), CompilationConfig::default());
    let (mut ids, mut made) = (library.own_ids().to_vec(), Made::new());
    match order {
        Order::Forward => add(&library, policy, &ids, &mut made),
        Order::BackwardInHalves => {
            ids.reverse();
            let (first, second) = ids.split_at(ids.len() / 2);
            add(&library, policy, first, &mut made);
            add(&library, policy, second, &mut made);
        }
    }
    made
}

pub fn are_same(some: &Made, others: &Made) -> bool {
    let is_in_others = |id, it| others.get(id).is_some_and(|other| other.is_same(it));
    some.len() == others.len() && some.iter().all(|(id, it)| is_in_others(id, it))
}

fn add(library: &Library<'_, '_>, policy: Policy, ids: &[ItemId], made: &mut Made) {
    let mut session = Session::new(ItemId::root("test"), library, policy);
    for &id in ids {
        if let Ok(mut written) = session.function(id) {
            made.insert(id, written.pack());
        }
        while let Some(instance) = session.next_instance() {
            if let Ok(mut written) = session.write() {
                made.insert(instance.id, written.pack());
            }
        }
    }
}

fn shelf_of<'a>(program: &'a Program, seed: u64, name: &'a Name) -> Shelf<'a> {
    let mut shelf = Shelf::new();
    for (id, declaration) in &program.declarations {
        shelf.declare(*id, Declared { name, declaration });
    }
    for (id, function) in &program.functions {
        let defined = Defined {
            name,
            header: None,
            body: Some(function),
            hint: hint_for(*id, seed),
            is_generic: function.get().generics.parameter_count > 0,
        };
        shelf.define(*id, defined);
    }
    shelf
}

/// The interpreter runs another function in place of `Overflow`.
fn hint_for(id: ItemId, seed: u64) -> Hint {
    if id == Fixed::Overflow.id() {
        return Hint::Never;
    }
    [Hint::Inline, Hint::Never, Hint::Unmarked][((seed / 7 + id.to_bits()) % 3) as usize]
}
