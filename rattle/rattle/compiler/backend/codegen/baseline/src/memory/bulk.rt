// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Copying, filling and comparing bytes, by the runtime's routines.

ghost { from Rattle.mir.specs.Meaning use bulk_op_of, operand_of };
ghost { from Rattle.x64_backend.specs.Emits use Emits };
ghost { use Rattle.x64_refinement.specs.Internal.Memory.Bulk as spec };
ghost { from RattleLemmas.Results use OnOk };
ghost { from std.List use map };

use crate::codegen::Codegen;
use crate::refusal::Refusal;
use mir::{BulkOp, List, Local, Operand};
use object::Runtime;

pub fn bulk(
    pass: &mut Codegen<'_>,
    local: Local,
    op: BulkOp,
    operands: List<'_, Operand>,
) -> Result<(), Refusal>
    ensures {
        OnOk result (
          Emits pass.old pass.new
            (λ plan. spec.BulkCode plan local (bulk_op_of op) (map operand_of operands)))
    }
{
    pass.expect_unlent(local)?;
    pass.load_operands(operands)?;
    transfer(pass, local, op)?;
    Ok(())
}

fn transfer(pass: &mut Codegen<'_>, local: Local, op: BulkOp) -> Result<(), Refusal>
    ensures {
        OnOk result (Emits pass.old pass.new (λ plan. spec.Transfer plan local (bulk_op_of op)))
    }
{
    match op {
        BulkOp::CopyNonoverlapping | BulkOp::CopyBytes => pass.call_runtime(Runtime::Copy),
        BulkOp::FillBytes => pass.call_runtime(Runtime::Fill),
        BulkOp::CompareBytes => {
            pass.call_runtime(Runtime::Compare);
            pass.store_scalar(local)?;
        }
    }
    Ok(())
}
