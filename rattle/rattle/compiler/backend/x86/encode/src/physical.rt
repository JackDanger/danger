// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether an instruction's registers are the processor's.

ghost { from Rattle.parts.specs.Spells use Real, RealMem, RealRm };
ghost { from RattleLemmas.Tests use Passes as T };

use parts::Operands;
use x64::{Mem, RSP, Rm};

#[inline(always)]
fn is_physical_mem(mem: Mem) -> bool
    ensures { T result → RealMem mem }
{
    match mem {
        Mem::Base { base, .. } => base.n < 16,
        Mem::Indexed { base, index, .. } => base.n < 16 && index.n < 16 && index.n != RSP.n,
        Mem::Scaled { index, .. } => index.n < 16 && index.n != RSP.n,
    }
}

fn is_physical_rm(rm: &Rm) -> bool
    ensures { T result → RealRm rm.now }
{
    match rm {
        Rm::Reg { reg } => reg.n < 16,
        Rm::Mem { mem } => is_physical_mem(*mem),
    }
}

pub fn is_physical(operands: &Operands) -> bool
    ensures { T result → Real operands.now }
{
    match operands {
        Operands::None | Operands::VexAlone => true,
        Operands::InOpcode { reg } => *reg < 16,
        Operands::ModRm { reg, rm } => *reg < 16 && is_physical_rm(rm),
        Operands::Vex {
            reg,
            second,
            rm,
            ..
        } => *reg < 16 && *second < 16 && is_physical_rm(rm),
        Operands::Rip { reg } => *reg < 16,
        Operands::Missing => false,
    }
}
