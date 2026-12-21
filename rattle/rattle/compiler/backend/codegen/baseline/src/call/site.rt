// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A call of a generic function by name.

ghost { from Rattle.limits.specs.TheConstants use MAX_OFFSET };
ghost { from Rattle.mir.specs.Meaning use generic_arg_of, operand_of };
ghost { from Rattle.x64_backend.specs.Emits use EmitsUsing };
ghost { from Rattle.x64_backend.specs.Frames.Slots use first_argument };
ghost { use Rattle.x64_refinement.specs.Internal.Call as spec };
ghost { from RattleLemmas.Results use OnOk };
ghost { from std.List use map };

use crate::codegen::Codegen;
use crate::refusal::Refusal;
use assembler::Register::Rax;
use base::ItemId;
use limits::MAX_OFFSET;
use mir::{GenericArg, List, Local, Operand};

impl<'a> Codegen<'a> {
    /// A scope's own types have no layout until run time, so it leaves passing them to the thunk.
    pub fn call_site(
        &mut self,
        local: Local,
        id: ItemId,
        generic_args: List<'_, GenericArg>,
        arguments: List<'_, Operand>,
    ) -> Result<(), Refusal>
        requires is_generic { generic_args ≡ first_argument generic_args ∷ drop 1 generic_args }
        requires fits { 16 * length arguments ≤ MAX_OFFSET }
        ensures {
            OnOk result (
              EmitsUsing self.old self.new (λ plan.
                spec.CallSite plan self.old.depth local id
                  (map generic_arg_of generic_args)
                  (map operand_of arguments)))
        }
    {
        if self.generics.are_of_scope() {
            self.call_thunk(local, id, generic_args, arguments)?;
            return Ok(());
        }
        self.call_by_signature(local, id, generic_args, arguments)?;
        Ok(())
    }

    fn call_thunk(
        &mut self,
        local: Local,
        id: ItemId,
        generic_args: List<'_, GenericArg>,
        arguments: List<'_, Operand>,
    ) -> Result<(), Refusal>
        requires is_generic { generic_args ≡ first_argument generic_args ∷ drop 1 generic_args }
        requires fits { 16 * length arguments ≤ MAX_OFFSET }
        ensures {
            OnOk result (
              EmitsUsing self.old self.new (λ plan.
                spec.CallThunk plan self.old.depth local id
                  (map generic_arg_of generic_args)
                  (map operand_of arguments)))
        }
    {
        self.load_site(Rax, id, generic_args)?;
        self.call_through(local, arguments)?;
        Ok(())
    }

    fn call_by_signature(
        &mut self,
        local: Local,
        id: ItemId,
        generic_args: List<'_, GenericArg>,
        arguments: List<'_, Operand>,
    ) -> Result<(), Refusal>
        requires is_generic { generic_args ≡ first_argument generic_args ∷ drop 1 generic_args }
        requires fits { 16 * length arguments ≤ MAX_OFFSET }
        ensures {
            OnOk result (
              EmitsUsing self.old self.new (λ plan.
                spec.CallGeneric plan
                  (plan.signatures id)
                  self.old.depth local id
                  (map generic_arg_of generic_args)
                  (map operand_of arguments)))
        }
    {
        let Some(signature) = self.signatures.get(id) else {
            return Err(Refusal::MissingSignature);
        };
        self.call_generic(local, id, signature, generic_args, arguments)?;
        Ok(())
    }
}
