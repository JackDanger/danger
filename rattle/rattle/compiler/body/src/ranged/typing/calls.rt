// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tests of calls.

ghost { from Rattle.body.specs.Internal.Testing use HasSupertraits, IsFound, KeepsFound };
ghost { from Rattle.body.specs.Ranges use CalleeIn, HasArguments, HasType, OperandIn };
ghost { from Rattle.body.specs.Reading use read };
ghost { from Rattle.body.specs.Storage use within };
ghost {
  from Rattle.body.specs.Typing use
    Accepts, HasTrait, Includes, IsDynAt, IsMethod, IsReceiver, IsStatic, operand_count,
    supertrait_at
};
ghost { from Rattle.types.specs.Internal.Viewing use seen };
ghost { from Rattle.types.specs.Checks.Kinds use AreArguments, lifetime_count };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Tests use IsTrue };

use super::Test;
use crate::{Arguments, Callee, Operand};
use base::ItemId;
use types::{
    Head, Item, ItemKind, Part, Sort, Ty, lifetime_count, parameter_count, parts_of, trait_in,
};

impl<'a> Test<'a> {
    #[inline]
    pub(super) fn accepts(self, callee: Callee, operands: &[Operand]) -> bool
        requires { CalleeIn (read self.of) callee × All (OperandIn (read self.of)) operands.now }
        ensures {
            IsTrue result ↔ Accepts (seen self.view) (read self.of) callee operands.now
        }
    {
        match callee {
            Callee::DynMethod {
                trait_id,
                index,
                arguments,
                ..
            } => match operands.first() {
                Some(first) => {
                    self.is_receiver(trait_id, *first)
                        && self.is_method(trait_id, index, arguments, operands.len())
                }
                None => false,
            },
            Callee::Indirect(pointer) => {
                self.takes(operands.len(), self.of.declaration(pointer).ty)
            }
            _ => self.is_static(callee, operands.len()),
        }
    }

    #[inline]
    pub(super) fn is_static(self, callee: Callee, count: usize) -> bool
        requires { CalleeIn (read self.of) callee }
        ensures {
            IsTrue result ↔ IsStatic (seen self.view) (read self.of) callee count
        }
    {
        match callee {
            Callee::Function(id, arguments) => match self.view.find(id) {
                Some(item) => {
                    self.instantiates(item, 0, 0, arguments) && is_called_with(item, count)
                }
                None => false,
            },
            Callee::Method {
                witness,
                trait_id,
                index,
                arguments,
            } => {
                self.scope().shows(witness) == Some(trait_id)
                    && self.is_method(trait_id, index, arguments, count)
            }
            _ => false,
        }
    }

    fn is_method(self, trait_id: ItemId, index: u32, arguments: Arguments, count: usize) -> bool
        requires { HasArguments (read self.of) arguments }
        ensures {
            IsTrue result
            ↔ IsMethod (seen self.view) (read self.of) trait_id index arguments count
        }
    {
        if let Some(outer) = self.view.find_a(Sort::Trait, trait_id)
            && let ItemKind::Trait(it) = outer.kind()
            && let Some(id) = it.methods().get(index as usize)
            && let Some(method) = self.view.find(*id)
        {
            let (lifetimes, parameters) = (lifetime_count(outer), parameter_count(outer));
            return self.instantiates(method, lifetimes, parameters, arguments)
                && is_called_with(method, count);
        }
        false
    }

    /// The item inherits this many lifetimes and parameters.
    #[inline]
    fn instantiates(self, item: &Item, lifetimes: u64, parameters: u64, own: Arguments) -> bool
        requires has { HasArguments (read self.of) own }
        requires few { (lifetimes ≤ 4294967295) × (parameters ≤ 4294967295) }
        ensures {
            let it = read self.of in
            IsTrue result
            ↔ (lifetimes + length (within it.tables.lifetimes own.lifetimes)
                ≤ lifetime_count item.now)
              × AreArguments
                  (seen self.view)
                  it.table it.generics item.now parameters
                  (within it.tables.types own.terms)
                  0
        }
    {
        lifetimes + self.of.lifetimes(own).len() as u64 <= lifetime_count(item)
            && self
                .scope()
                .are_arguments(item, parameters, self.of.terms(own), 0)
    }

    fn is_receiver(self, trait_id: ItemId, operand: Operand) -> bool
        requires { OperandIn (read self.of) operand }
        ensures {
            IsTrue result ↔ IsReceiver (seen self.view) (read self.of) trait_id operand
        }
    {
        match operand {
            Operand::Copy(variable) | Operand::Move(variable) => {
                self.points_to_dyn(trait_id, self.of.declaration(variable).ty)
            }
            Operand::Constant(..) => false,
        }
    }

    fn points_to_dyn(self, trait_id: ItemId, ty: Ty) -> bool
        requires { HasType (read self.of) ty }
        ensures {
            let world = seen self.view in
            let it = read self.of in
            IsTrue result ↔ IsDynAt world it 0 (HasTrait world it trait_id) ty
        }
    {
        match self.dyn_at(0, ty) {
            Some(object) => self.has_trait(trait_id, self.of.table().children_at(object)),
            None => false,
        }
    }

    fn has_trait(self, wanted: ItemId, bounds: &[Ty]) -> bool
        ensures {
            IsTrue result ↔ HasTrait (seen self.view) (read self.of) wanted bounds.now
        }
    {
        for bound in bounds {
            if let Some(id) = trait_in(self.of.table(), *bound)
                && self.includes(id, wanted)
            {
                return true;
            }
        }
        false
    }

    fn includes(self, trait_id: ItemId, wanted: ItemId) -> bool
        ensures { IsTrue result ↔ Includes (seen self.view) trait_id wanted }
    {
        if trait_id == wanted {
            return true;
        }

        let (mut found, mut next) = (vec![trait_id], 0);
        while let Some(&id) = found.get(next) {
            if id == wanted {
                return true;
            }
            self.add_supertraits(trait_id, id, &mut found);
            next += 1;
        }
        false
    }

    /// Adds those of `id` that are new.
    fn add_supertraits(self, first: ItemId, id: ItemId, found: &mut Vec<ItemId>)
        requires {
            Includes (seen self.view) first id
            × All (Includes (seen self.view) first) found.old
        }
        ensures includes { All (Includes (seen self.view) first) found.new }
        ensures keeps { KeepsFound found.old found.new }
        ensures adds { HasSupertraits (seen self.view) found.new id }
    {
        let Some(item) = self.view.find(id) else {
            return;
        };
        for index in 0..parts_of(item).len() {
            if let Some(next) = self.supertrait_at(item, index) {
                add_if_new(found, next);
            }
        }
    }

    fn supertrait_at(self, item: &Item, index: usize) -> Option<ItemId>
        ensures { result ≡ supertrait_at (seen self.view) item.now index }
    {
        let table = item.own_table();
        if let Some(Part::Witness(bound)) = parts_of(item).get(index)
            && let Some(subject) = table.children_at(*bound).first()
            && matches!(table.head_at(*subject), Head::Parameter(0))
        {
            return trait_in(table, *bound);
        }
        None
    }
}

fn add_if_new(found: &mut Vec<ItemId>, id: ItemId)
    ensures keeps { KeepsFound found.old found.new }
    ensures found { IsFound found.new id }
    ensures only {
        (found.new ≡ found.old) ⊎ (found.new ≡ found.old ++ [ id ])
    }
{
    if !found.contains(&id) {
        found.push(id);
    }
}

#[inline]
fn is_called_with(item: &Item, count: usize) -> bool
    ensures { IsTrue result ↔ operand_count item.now ≡ Some count }
{
    match item.kind() {
        ItemKind::Function(it) => {
            item.own_table()
                .children_at(it.ty())
                .len()
                .saturating_sub(1)
                == count
        }
        ItemKind::Const(_) => count == 0,
        _ => false,
    }
}
