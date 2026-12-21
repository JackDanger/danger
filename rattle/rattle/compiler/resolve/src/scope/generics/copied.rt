// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The generics of a method that nobody writes, which are those of its trait's.

ghost { from Rattle.resolve.specs.Scopes use Declares, IsReady, items_of };
ghost { from Rattle.types.specs.Closure.Closed use HasItsTraits };
ghost { from Rattle.types.specs.Closure.Mentions use outliving };
ghost { from Rattle.types.specs.Ranges use HasAll };
ghost { from Rattle.types.specs.Table use Has, HasAny };

use crate::scope::{Generic, Scope};
use crate::terms::{Arguments, TraitBound};
use base::Name;
use types::proved::Inference;
use types::{Item, Outlives, Parameter, Table, Ty};

impl<'a> Scope<'a> {
    /// Declares a generic method's own parameters and bounds, and adds each to its trait's arguments.
    pub(crate) fn copy_generics(
        &mut self,
        types: &mut Inference,
        method: &'a Item,
        arguments: &mut Arguments,
    )
        requires ready { IsReady self.old types.old }
        requires has { HasAll types.old.table arguments.old.terms }
        requires names { HasItsTraits (items_of self.old) method.now }
        ensures keeps { Declares self.old self.new types.old types.new }
        ensures has { HasAll types.new.table arguments.new.terms }
    {
        let (table, generics) = (method.own_table(), method.generics());
        let inherited = arguments.terms.len();
        if generics.parameters().len() <= inherited && !adds_outlives(self.items(), method) {
            return;
        }

        self.is_copied = true;
        for index in inherited..generics.parameters().len() {
            let own = self.copy_parameter(types, arguments, method, index);
            arguments.push(own);
        }
        for &outlives in generics.outlives() {
            self.copy_outlives(types, arguments, table, outlives);
        }
    }

    /// A copied lifetime may have the name of one of its impl's.
    pub(crate) fn lifetime_name(&self, earlier: &[Name], written: &str) -> Name {
        let name = Name::new(written);
        if self.is_copied && earlier.contains(&name) {
            return Name::new(&format!("{written}-own"));
        }
        name
    }

    /// So may a copied type or constant.
    pub(crate) fn parameter_name(&self, index: usize, written: &str) -> Name {
        if self.is_copied && index >= self.inherited as usize {
            return Name::new(&format!("{written}-own"));
        }
        Name::new(written)
    }

    fn copy_parameter(
        &mut self,
        types: &mut Inference,
        at: &Arguments,
        method: &'a Item,
        index: usize,
    ) -> Ty
        requires ready { IsReady self.old types.old }
        requires at { HasAll types.old.table at.now.terms }
        requires declared {
            (index < length method.now.generics.parameters)
            × HasItsTraits (items_of self.old) method.now
        }
        ensures keeps { Declares self.old self.new types.old types.new }
        ensures has { Has types.new.table result }
    {
        if let Some((trait_id, declared)) = self.items().parameter_bound(method, index) {
            let ty = self.copy_type(types, at, method.table(), declared);
            return self.add_witness(types, TraitBound { trait_id, ty });
        }
        match &method.generics().parameters()[index] {
            Parameter::Type(name) => self.add_parameter(types, Generic::Type(name.as_str())),
            Parameter::Const(name) => {
                let ty = method.generics().const_type(at.terms.len());
                self.add_parameter(types, Generic::Const(name.as_str(), ty))
            }
            Parameter::Witness(_) => unreachable!(),
        }
    }

    fn copy_outlives(
        &mut self,
        types: &mut Inference,
        at: &Arguments,
        from: &Table,
        outlives: Outlives,
    )
        requires ready { IsReady self.old types.old }
        requires at { HasAll types.old.table at.now.terms }
        requires declared { HasAny from.now (outliving outlives) }
        ensures keeps { Declares self.old self.new types.old types.new }
    {
        match outlives {
            Outlives::Lifetime { longer, shorter } => self.outlives.push(Outlives::Lifetime {
                longer: at.instance_of(types, longer),
                shorter: at.instance_of(types, shorter),
            }),
            Outlives::Type(declared, shorter) => {
                let ty = self.copy_type(types, at, from, declared);
                self.cover(types);
                self.outlives
                    .push(Outlives::Type(ty, at.instance_of(types, shorter)));
            }
        }
    }

    /// A type in a trait's method's header, as its impl would write it.
    pub(crate) fn copy_type(
        &mut self,
        types: &mut Inference,
        at: &Arguments,
        from: &Table,
        declared: Ty,
    ) -> Ty
        requires ready { IsReady self.old types.old }
        requires at { HasAll types.old.table at.now.terms }
        requires declared { Has from.now declared }
        ensures keeps { Declares self.old self.new types.old types.new }
        ensures has { Has types.new.table result }
    {
        let instance = at.apply(types, from, declared);
        let instance = self.with_supertrait_impls(types, instance);
        self.normalize(types, instance)
    }
}

fn adds_outlives(items: &types::Items, method: &Item) -> bool {
    if let types::ItemKind::Function(signature) = method.kind()
        && let Some(id) = signature.owner().enclosing_trait()
        && let Some(of_trait) = items.find(id)
    {
        return method.generics().outlives().len() > of_trait.generics().outlives().len();
    }
    false
}
