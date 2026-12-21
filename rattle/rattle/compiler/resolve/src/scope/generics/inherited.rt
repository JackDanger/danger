// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The generics that a scope takes from an item, or a member from its owner's scope.

ghost { from Rattle.resolve.specs.Scopes use Declares, IsReady, Stays, items_of };
ghost { from Rattle.resolve.specs.Terms use Adds, HasTrait };
ghost { from Rattle.types.specs.Closure.Closed use HasItsTraits, Knows };
ghost { from Rattle.types.specs.Known use IsIn, Keeps };
ghost { from Rattle.types.specs.Closure.Mentions use outliving };
ghost { from Rattle.types.specs.Ranges use HasAll };
ghost { from Rattle.types.specs.Table use Has, HasAny };

use crate::scope::impl_trait::copy_all;
use crate::scope::level::Levels;
use crate::scope::{Generic, Scope, identity};
use crate::terms::Arguments;
use base::{ItemId, SmallVec, checked};
use types::proved::Inference;
use types::{Item, Outlives, Parameter, Table, Ty};

impl<'a> Scope<'a> {
    ghost { from Rattle.resolve.specs.Scopes use Declares, IsReady, Stays, items_of };

    /// Takes an item's parameters as the first of this scope's.
    pub(crate) fn inherit(&mut self, types: &mut Inference, item: &'a Item)
        requires given { IsReady self.old types.old }
        requires names { HasItsTraits (items_of self.old) item.now }
        ensures keeps { Declares self.old self.new types.old types.new }
        ensures known {
            IsIn (items_of self.old) item.now → Keeps (items_of self.old) types.old types.new
        }
    {
        let (table, generics) = (item.own_table(), item.generics());
        self.levels = Levels::inherited(generics);
        self.maybe_sized.extend_from_slice(generics.maybe_sized());
        for name in generics.lifetimes() {
            self.add_lifetime(name.as_str());
        }

        let own = identity(
            types,
            generics.lifetimes().len(),
            generics.levels().len(),
            generics.parameters().len(),
        );
        for index in 0..generics.parameters().len() {
            self.inherit_parameter(types, &own, item, index);
        }
        for &outlives in generics.outlives() {
            self.inherit_outlives(types, &own, table, outlives);
        }
        self.inherited = checked::to_u32(self.parameters.len());
    }

    fn inherit_parameter(
        &mut self,
        types: &mut Inference,
        own: &Arguments,
        item: &'a Item,
        index: usize,
    )
        requires ready { IsReady self.old types.old }
        requires own { HasAll types.old.table own.now.terms }
        requires declared { index < length item.now.generics.parameters }
        requires names { HasItsTraits (items_of self.old) item.now }
        ensures keeps { Declares self.old self.new types.old types.new }
        ensures known {
            Knows (items_of self.old) item.now.table → Adds (items_of self.old) types.old types.new
        }
    {
        if let Some(bound) = self.items().parameter_bound(item, index) {
            if item.generics().is_unwritten(index) {
                let unused = own.apply_bound(types, item.table(), bound);
                self.add_witness(types, unused);
                return;
            }
            return self.assume_declared(types, own, item.table(), bound);
        }
        match &item.generics().parameters()[index] {
            Parameter::Type(name) => self.parameters.push(Generic::Type(name.as_str())),
            Parameter::Const(name) => {
                let ty = item.generics().const_type(index);
                self.parameters.push(Generic::Const(name.as_str(), ty));
            }
            Parameter::Witness(_) => {}
        }
    }

    pub(crate) fn assume_declared(
        &mut self,
        types: &mut Inference,
        own: &Arguments,
        from: &Table,
        declared: (ItemId, Ty),
    )
        requires ready { IsReady self.old types.old }
        requires own { HasAll types.old.table own.now.terms }
        requires declared { HasTrait (items_of self.old) declared.0 × Has from.now declared.1 }
        ensures keeps { Declares self.old self.new types.old types.new }
        ensures known {
            Knows (items_of self.old) from.now → Adds (items_of self.old) types.old types.new
        }
    {
        let bound = own.apply_bound(types, from, declared);
        self.assume(types, bound);
    }

    fn inherit_outlives(
        &mut self,
        types: &mut Inference,
        own: &Arguments,
        from: &Table,
        outlives: Outlives,
    )
        requires ready { IsReady self.old types.old }
        requires own { HasAll types.old.table own.now.terms }
        requires declared { HasAny from.now (outliving outlives) }
        ensures keeps { Declares self.old self.new types.old types.new }
        ensures known {
            Knows (items_of self.old) from.now → Adds (items_of self.old) types.old types.new
        }
    {
        let Outlives::Type(declared, shorter) = outlives else {
            return self.outlives.push(outlives);
        };
        let ty = own.apply(types, from, declared);
        self.cover(types);
        self.outlives.push(Outlives::Type(ty, shorter));
    }

    /// Takes an item's parameters as this scope's own.
    pub(crate) fn adopt(&mut self, types: &mut Inference, item: &'a Item)
        requires given { IsReady self.old types.old }
        requires names { HasItsTraits (items_of self.old) item.now }
        ensures { Declares self.old self.new types.old types.new }
    {
        self.inherit(types, item);
        self.inherited = 0;
    }

    pub(crate) fn for_member(&self) -> Scope<'a>
        ensures { Stays self.now result }
    {
        let mut member = self.with_its_types();
        member.inherit_levels(self);
        member
    }

    fn with_its_types(&self) -> Scope<'a>
        ensures { Stays self.now result }
    {
        let mut member = Scope::new(self.definitions, self.module);
        member.type_count = self.type_count;
        member.self_ty = self.self_ty;
        member.awaits_self = self.awaits_self;
        member.own_name = self.own_name;
        member.lifetimes = SmallVec::from_slice(self.lifetimes.as_slice());
        member.witnesses = SmallVec::from_slice(self.witnesses.as_slice());
        member.parameters = SmallVec::from_slice(self.parameters.as_slice());
        member.facts = SmallVec::from_slice(self.facts.as_slice());
        member.impl_types = copy_all(&self.impl_types);
        member.returned = self.returned.to_vec();
        member.outlives = self.outlives.to_vec();
        member.inherited = checked::to_u32(self.parameters.len());
        member
    }
}
