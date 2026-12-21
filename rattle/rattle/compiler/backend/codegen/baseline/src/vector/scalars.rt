// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An expression on scalars, in one lane.

ghost { from Rattle.mir.specs.Meaning use intrinsic_of, operand_of, rvalue_of };
ghost { from Rattle.x64_backend.specs.Emits use Agrees, Emits, EmitsUsing };
ghost { from Rattle.x64_backend.specs.Statements.Forms use computes_lane, is_for_lanes };
ghost { from Rattle.x64_refinement.specs.Internal.Frame use Plan };
ghost {
  from Rattle.x64_refinement.specs.Internal.Intrinsic.Lanewise use FetchAll, in_lane as lane_for
};
ghost { use Rattle.x64_refinement.specs.Internal.Intrinsic.Vector as spec };
ghost { use RattleLanguage.Syntax as Mir };
ghost { from RattleLemmas.Results use IfOk, OnOk };
ghost { from std.List use map };

use crate::codegen::Codegen;
use crate::long::wide::funnel_value;
use crate::refusal::Refusal;
use crate::vector::lanes::{Lanes, fetch, load_plain};
use assembler::Instruction::*;
use assembler::Register::*;
use assembler::Source::Imm;
use mir::{Intrinsic, List, Operand, Rvalue};

/// Leaves its value in the current lane in `rdx:rax`.
pub fn in_lane(pass: &mut Codegen<'_>, lanes: Lanes, rvalue: Rvalue<'_>) -> Result<(), Refusal>
    ensures {
        OnOk result (
          EmitsUsing pass.old pass.new
            (λ plan. spec.InLane plan lanes.depth pass.old.depth (rvalue_of rvalue)))
    }
{
    if let Rvalue::Intrinsic(intrinsic, operands) = rvalue {
        intrinsic_in_lane(pass, lanes, &intrinsic, operands)?;
        return Ok(());
    }

    let scalar = fetch_operands(pass, lanes, rvalue)?;
    compute(pass, scalar)?;
    Ok(())
}

/// The same expression, over its operands' current lanes.
fn fetch_operands<'a>(
    pass: &mut Codegen<'_>,
    lanes: Lanes,
    rvalue: Rvalue<'a>,
) -> Result<Rvalue<'a>, Refusal>
    ensures emits {
        OnOk result (
          Emits pass.old pass.new
            (λ plan. FetchAll plan lanes.depth (spec.operands_of (rvalue_of rvalue))))
    }
    ensures renamed {
        IfOk result λ it. (plan : Plan)
          → Agrees plan pass.old
          → rvalue_of it ≡ spec.renamed (lane_for plan) (rvalue_of rvalue)
    }
    ensures works { OnOk result (Mir.works_on_lanes (rvalue_of rvalue) ≡ true) }
    ensures form { IfOk result λ it. computes_lane it ≡ true }
{
    match rvalue {
        Rvalue::Operand(a) => Ok(Rvalue::Operand(fetch(pass, lanes, a)?)),
        Rvalue::Unary(op, ty, a) => Ok(Rvalue::Unary(op, ty, fetch(pass, lanes, a)?)),
        Rvalue::Binary(op, ty, a, b) => {
            let left = fetch(pass, lanes, a)?;
            let right = fetch(pass, lanes, b)?;
            Ok(Rvalue::Binary(op, ty, left, right))
        }
        Rvalue::MulAdd(mode, ty, a, b, c) => {
            let left = fetch(pass, lanes, a)?;
            let right = fetch(pass, lanes, b)?;
            let addend = fetch(pass, lanes, c)?;
            Ok(Rvalue::MulAdd(mode, ty, left, right, addend))
        }
        Rvalue::Cast(from, to, a) => Ok(Rvalue::Cast(from, to, fetch(pass, lanes, a)?)),
        Rvalue::TruncatingCast(from, to, a) => Ok(Rvalue::TruncatingCast(
            from,
            to,
            fetch(pass, lanes, a)?,
        )),
        Rvalue::SaturatingCast(from, to, a) => Ok(Rvalue::SaturatingCast(
            from,
            to,
            fetch(pass, lanes, a)?,
        )),
        Rvalue::RoundingCast(mode, from, to, a) => Ok(Rvalue::RoundingCast(
            mode,
            from,
            to,
            fetch(pass, lanes, a)?,
        )),
        Rvalue::BitCast(from, to, a) => Ok(Rvalue::BitCast(from, to, fetch(pass, lanes, a)?)),
        Rvalue::ChooseBits(format, a) => Ok(Rvalue::ChooseBits(format, fetch(pass, lanes, a)?)),
        _ => Err(Refusal::IllTyped),
    }
}

fn compute(pass: &mut Codegen<'_>, rvalue: Rvalue<'_>) -> Result<(), Refusal>
    requires { computes_lane rvalue ≡ true }
    ensures {
        OnOk result (
          EmitsUsing pass.old pass.new
            (λ plan. spec.ScalarValue plan pass.old.depth (rvalue_of rvalue)))
    }
{
    if let Rvalue::Operand(operand) = rvalue {
        load_plain(pass, operand)?;
    } else if pass.needs_long(&rvalue) {
        pass.long_value(rvalue)?;
    } else {
        pass.scalar_value(rvalue)?;
    }
    Ok(())
}

fn intrinsic_in_lane(
    pass: &mut Codegen<'_>,
    lanes: Lanes,
    intrinsic: &Intrinsic<'_>,
    operands: List<'_, Operand>,
) -> Result<(), Refusal>
    ensures {
        OnOk result (
          EmitsUsing pass.old pass.new (λ plan.
            spec.InLane plan lanes.depth pass.old.depth
              (Mir.intrinsic (intrinsic_of intrinsic.now) (map operand_of operands))))
    }
{
    if !works_on_lanes(intrinsic) {
        return Err(Refusal::IllTyped);
    }

    let scalars = fetch_all(pass, lanes, operands)?;
    compute_intrinsic(pass, intrinsic, List::new(&scalars))?;
    Ok(())
}

fn works_on_lanes(intrinsic: &Intrinsic<'_>) -> bool
    ensures { result ≡ is_for_lanes intrinsic.now }
{
    matches!(
        intrinsic,
        Intrinsic::Offset
            | Intrinsic::Addr
            | Intrinsic::WithAddr
            | Intrinsic::ExposeProvenance
            | Intrinsic::WithExposedProvenance
            | Intrinsic::FunnelShl
            | Intrinsic::FunnelShr
    )
}

fn fetch_all(
    pass: &mut Codegen<'_>,
    lanes: Lanes,
    operands: List<'_, Operand>,
) -> Result<Vec<Operand>, Refusal>
    ensures emits {
        OnOk result (
          Emits pass.old pass.new
            (λ plan. FetchAll plan lanes.depth (map operand_of operands)))
    }
    ensures renamed {
        IfOk result λ it. (plan : Plan)
          → Agrees plan pass.old
          → map operand_of it ≡ map (lane_for plan) (map operand_of operands)
    }
{
    let mut scalars = Vec::new();
    for operand in operands {
        scalars.push(fetch(pass, lanes, operand)?);
    }
    Ok(scalars)
}

fn compute_intrinsic(
    pass: &mut Codegen<'_>,
    intrinsic: &Intrinsic<'_>,
    operands: List<'_, Operand>,
) -> Result<(), Refusal>
    requires { is_for_lanes intrinsic.now ≡ true }
    ensures {
        OnOk result (
          EmitsUsing pass.old pass.new (λ plan.
            spec.ScalarValue plan pass.old.depth
              (Mir.intrinsic (intrinsic_of intrinsic.now) (map operand_of operands))))
    }
{
    match *intrinsic {
        Intrinsic::FunnelShl => funnel_value(pass, true, operands)?,
        Intrinsic::FunnelShr => funnel_value(pass, false, operands)?,
        _ => {
            let count = operands.len();
            pass.load_operands(operands)?;
            pass.operate(intrinsic, count)?;
            pass.emit(Mov(Rdx, Imm(0)));
        }
    }
    Ok(())
}
