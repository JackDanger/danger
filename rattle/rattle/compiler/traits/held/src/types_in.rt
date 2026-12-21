// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An inference and a solver, for one item's types.

ghost { from Rattle.traits.specs.Solving use IsReady };
ghost { from Rattle.types.specs.Arity use Cover };
ghost { from Rattle.types.specs.Closure.Closed use IsClosed, Knows };
ghost { from Rattle.types.specs.Layout.Lookup use Items };
ghost { from Rattle.types.specs.Ranges use HasAll };
ghost { from RattleLemmas.Options use IfSome };

use crate::holdings::copy_of;
use base::ItemId;
use std::marker::Model;
use traits::proved::Solver;
use traits::{Impls, Trust};
use types::proved::Inference;
use types::{Head, ItemKind, Items, Lifetime, Table, Ty};

/// A type that it doesn't have is a flaw, and reads as an error.
#[derive(Drop)]
pub(crate) struct TypesIn<'a> {
    items: &'a Items,
    solver: Solver<'a>,
    inference: Inference,
    ghost invariant: {
        (solver.items.now ≡ items.now) × IsReady solver inference × IsClosed items.now
    },
}

impl<'a> Model for TypesIn<'a> {
    ghost Value = { Items };

    ghost TypesIn = {
        λ items solver inference. items.now
    };
}

impl<'a> TypesIn<'a> {
    pub fn new(items: &'a Items, impls: &'a Impls, item: ItemId, trust: Trust) -> Option<Self> {
        if !items.is_closed() || items.find_known(item).is_none() {
            return None;
        }
        let mut inference = Inference::new();
        let mut solver = Solver::new(items, impls, &mut inference, item);
        solver.set_trust(trust);
        Some(TypesIn {
            items,
            solver,
            inference,
        })
    }

    pub fn has_failed(&self) -> bool {
        self.inference.take_flaw() || self.inference.has_given_up()
    }

    pub fn resolve(&self, ty: Ty) -> Ty {
        if self.inference.table().has(ty) {
            self.inference.resolve(ty)
        } else {
            ty
        }
    }

    pub fn head(&self, ty: Ty) -> Head {
        if self.inference.table().has(ty) {
            return self.inference.head(ty);
        }
        self.inference.note_flaw();
        Head::Error
    }

    pub fn children(&self, ty: Ty) -> &[Ty] {
        if self.inference.table().has(ty) {
            self.inference.children(ty)
        } else {
            &[]
        }
    }

    pub fn lifetimes(&self, ty: Ty) -> &[Lifetime] {
        if self.inference.table().has(ty) {
            self.inference.lifetimes(ty)
        } else {
            &[]
        }
    }

    /// Neither has an unknown.
    pub fn are_equal(&self, left: Ty, right: Ty) -> bool {
        let table = self.inference.table();
        table.has(left) && table.has(right) && self.inference.may_unify(left, right)
    }

    pub fn parameter(&mut self, index: u32) -> Ty {
        self.inference.leaf(Head::Parameter(index))
    }

    /// With their associated types worked out.
    pub fn instantiate(&mut self, from: &Table, types: &[Ty], arguments: &[Ty]) -> Option<Vec<Ty>>
        requires { Cover from.now arguments.now }
    {
        if !self.items.knows_table(from) {
            return None;
        }
        let mut instances = Vec::new();
        for &ty in types {
            instances.push(self.instance(from, ty, arguments)?);
        }
        Some(instances)
    }

    fn instance(&mut self, from: &Table, ty: Ty, arguments: &[Ty]) -> Option<Ty>
        requires known { Knows self.old from.now }
        requires count { Cover from.now arguments.now }
        ensures { self.new ≡ self.old }
    {
        if !from.has(ty) {
            return None;
        }
        let own = all_in(self.inference.table(), arguments)?;
        let mut goals = self.inference.take_goals();
        let instance = self.inference.instantiate(from, ty, &own, &mut goals);
        if self.solver.solve_fully(&mut self.inference, goals) {
            Some(instance)
        } else {
            None
        }
    }

    pub fn witness(&mut self, trait_id: ItemId, ty: Ty) -> Option<Ty> {
        if !self.inference.table().has(ty)
            || !matches!(self.items.find_known(trait_id)?.kind(), ItemKind::Trait(_))
        {
            return None;
        }
        self.solver.witness(&mut self.inference, trait_id, ty)
    }

    pub fn depends_on_lifetimes(&self, witness: Ty) -> bool {
        !self.inference.table().has(witness)
            || self.solver.depends_on_lifetimes(&self.inference, witness)
    }

    pub fn copy_into(&self, table: &mut Table, ty: Ty) -> Option<Ty> {
        copy_of(&self.inference, table, ty)
    }
}

/// The same types, if the table has them all.
pub(crate) fn all_in(table: &Table, types: &[Ty]) -> Option<Vec<Ty>>
    ensures has { IfSome result λ it. HasAll table.now it }
    ensures count { IfSome result λ it. length it ≡ length types.now }
{
    let mut found = Vec::with_capacity(types.len());
    for &ty in types {
        if !table.has(ty) {
            return None;
        }
        found.push(ty);
    }
    Some(found)
}
