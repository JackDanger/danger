// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Copying a scope's generics into an item's table.

ghost { from Rattle.resolve.specs.Scopes use IsReady, items_of };
ghost { from Rattle.types.specs.Closure.Closed use KeepsTraits, ParametersName };
ghost { from Rattle.types.specs.Fits use FitsGenerics, HasOutlives };
ghost { from Rattle.types.specs.Ranges use Grows, HasBounds, HasIndexed };

use crate::scope::{Generic, Scope, generics};
use crate::terms::{intern, intern_bound};
use base::{Name, checked};
use types::proved::Inference;
use types::{Generics, Goal, Interner, LevelParameters, Outlives, Parameter, Ty};

impl<'a> Scope<'a> {
    ghost { from Rattle.resolve.specs.Scopes use IsReady, items_of };

    /// Starts an item's table, with this scope's parameters.
    pub(crate) fn export(&self, types: &Inference) -> (Interner, Generics)
        requires { IsReady self.now types.now }
        ensures keeps { FitsGenerics result.0.table result.1 }
        ensures names { ParametersName (items_of self.now) result.0.table result.1.parameters }
    {
        self.export_with(types, self.inherited, self.levels.export())
    }

    /// The same, for an item that isn't a member.
    pub(crate) fn export_alone(&self, types: &Inference) -> (Interner, Generics)
        requires { IsReady self.now types.now }
        ensures keeps { FitsGenerics result.0.table result.1 }
        ensures names { ParametersName (items_of self.now) result.0.table result.1.parameters }
    {
        self.export_with(types, 0, self.levels.export_alone())
    }

    pub(crate) fn export_with(
        &self,
        types: &Inference,
        inherited: u32,
        levels: LevelParameters,
    ) -> (Interner, Generics)
        requires { IsReady self.now types.now }
        ensures keeps { FitsGenerics result.0.table result.1 }
        ensures names { ParametersName (items_of self.now) result.0.table result.1.parameters }
    {
        let mut table = Interner::with_capacity(
            checked::to_u32(self.parameters.len()),
            types.count().min(24) as usize,
        );

        let mut lifetimes = Vec::with_capacity(self.lifetimes.len());
        for &name in self.lifetimes.as_slice() {
            lifetimes.push(self.lifetime_name(&lifetimes, name));
        }

        let parameters = self.export_parameters(types, &mut table);
        let outlives = self.export_outlives(types, &mut table);
        let defaults = self.export_defaults(types, &mut table);
        self.export_goals(types, &mut table);
        let mut generics = Generics::new(lifetimes, parameters, outlives, defaults, inherited);
        generics.set_levels(levels);
        generics.set_const_types(generics::const_types(self.parameters.as_slice()));
        generics.set_maybe_sized(self.maybe_sized.clone());
        generics.set_imported(self.definitions.imported_impls(self.module).to_vec());
        (table, generics)
    }

    fn export_parameters(&self, types: &Inference, table: &mut Interner) -> Vec<Parameter>
        requires { IsReady self.now types.now }
        ensures grows { Grows table.old.table table.new.table }
        ensures has { HasBounds table.new.table result }
        ensures names { ParametersName (items_of self.now) table.new.table result }
    {
        let mut parameters = Vec::with_capacity(self.parameters.len());
        for index in 0..self.parameters.len() {
            self.export_parameter(types, index, table, &mut parameters);
        }
        parameters
    }

    fn export_parameter(
        &self,
        types: &Inference,
        index: usize,
        table: &mut Interner,
        all: &mut Vec<Parameter>,
    )
        requires parameter { IsReady self.now types.now × (index < length self.now.parameters) }
        requires has { HasBounds table.old.table all.old }
        requires names { ParametersName (items_of self.now) table.old.table all.old }
        ensures grows { Grows table.old.table table.new.table }
        ensures has { HasBounds table.new.table all.new }
        ensures names { ParametersName (items_of self.now) table.new.table all.new }
    {
        match self.parameters.as_slice()[index] {
            Generic::Type(name) => all.push(self.type_parameter(all.len(), name)),
            Generic::Const(name, _) => {
                all.push(Parameter::Const(self.parameter_name(all.len(), name)))
            }
            Generic::Witness(at) => all.push(Parameter::Witness(intern_bound(
                types,
                self.witnesses.as_slice()[at],
                table,
            ))),
            Generic::OwnWitness => {}
        }
    }

    fn export_outlives(&self, types: &Inference, table: &mut Interner) -> Vec<Outlives>
        requires { IsReady self.now types.now }
        ensures grows { Grows table.old.table table.new.table }
        ensures has { HasOutlives table.new.table result }
        ensures traits { KeepsTraits table.old.table table.new.table }
    {
        let mut outlives = Vec::new();
        for &entry in &self.outlives {
            outlives.push(match entry {
                Outlives::Type(ty, shorter) => Outlives::Type(intern(types, ty, table), shorter),
                other => other,
            });
        }

        outlives
    }

    /// Each is for a generic associated type whose `where` clauses may not hold.
    pub(crate) fn export_goals(&self, types: &Inference, table: &mut Interner)
        requires { IsReady self.now types.now }
        ensures grows { Grows table.old.table table.new.table }
        ensures traits { KeepsTraits table.old.table table.new.table }
    {
        for &goal in &self.goals {
            if let Goal::Part { witness, .. } = goal {
                intern(types, witness, table);
            }
        }
    }

    fn export_defaults(&self, types: &Inference, table: &mut Interner) -> Vec<(u32, Ty)>
        requires { IsReady self.now types.now }
        ensures grows { Grows table.old.table table.new.table }
        ensures has { HasIndexed table.new.table result }
        ensures traits { KeepsTraits table.old.table table.new.table }
    {
        let mut defaults = Vec::new();
        for &(index, ty) in &self.defaults {
            defaults.push((index, intern(types, ty, table)));
        }
        defaults
    }
}
