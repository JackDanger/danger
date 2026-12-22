// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where a witness's constants are. See `Constants.antt`.

ghost { from Rattle.interpreter.specs.Holding use Fits, Gives, Owns };
ghost { from RattleLemmas.Results use IfOk };

use crate::denotation::context::{Evaluator, or_fault};
use crate::denotation::operands::TypedPointer;
use crate::language::value::Value;
use crate::outcome::{Fault, Outcome, require};
use base::ItemId;
use layout::Concrete;
use mir::{ImplConstant, TermIndex};

impl Evaluator<'_> {
    fn constant_of<level l>(
        &self,
        witness: Concrete,
        trait_id: ItemId,
        index: u32,
    ) -> Result<ImplConstant, Fault>
        logic l
        requires { (Owns {l}) self.now.types witness }
    {
        let found = self.impl_of(witness)?;
        require(found.trait_id == trait_id, Fault::UnknownConstant)?;
        found
            .constants
            .clone()
            .nth(index as usize)
            .ok_or(Fault::UnknownConstant)
    }

    fn argument_of<level l>(
        &self,
        witness: Concrete,
        parameter: TermIndex,
    ) -> Result<Concrete, Outcome>
        logic l
        requires { (Owns {l}) self.now.types witness }
        ensures { IfOk result ((Owns {l}) self.now.types) }
    {
        or_fault(
            self.types.argument(witness, parameter),
            Fault::InvalidGenericArgument,
        )
    }

    /// A constant that is in a static is loaded at the type `ty`.
    pub(crate) fn load_constant<level l>(
        &mut self,
        ty: Concrete,
        witness: Concrete,
        trait_id: ItemId,
        index: u32,
    ) -> Result<Value, Outcome>
        logic l
        requires { (Owns {l}) self.old.types ty × (Owns {l}) self.old.types witness }
        ensures { (Gives {l}) self.old.types self.new.types (Fits {l}) result }
    {
        let (mut witness, mut trait_id, mut index) = (witness, trait_id, index);
        loop {
            match self.constant_of(witness, trait_id, index)? {
                ImplConstant::InStatic(id) => {
                    let pointer = self.world.find_static(id)?;
                    return self.load_value(TypedPointer::new(pointer, ty));
                }
                ImplConstant::Forwarded(parameter, inner_trait, inner_index) => {
                    witness = self.argument_of(witness, parameter)?;
                    trait_id = inner_trait;
                    index = inner_index;
                }
                ImplConstant::ConstParameter(parameter) => {
                    return Ok(self.const_value(self.argument_of(witness, parameter)?)?);
                }
            }
        }
    }
}
