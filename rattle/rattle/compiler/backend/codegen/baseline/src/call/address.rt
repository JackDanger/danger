// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The address of an argument. A constant is put in a temporary first.

ghost { from Rattle.assembler.specs.Assembler use When, ◌▹◌ };
ghost { from Rattle.assembler.types use instruction-Register as Register };
ghost { from Rattle.mir.specs.Meaning use operand_of };
ghost { from Rattle.x64_backend.specs.Bounds use IsSmall };
ghost { from Rattle.x64_backend.specs.Emits use Agrees, Emits, EmitsUsing };
ghost { from Rattle.x64_backend.specs.Meaning use passing_from, repr_from };
ghost { use Rattle.x64_refinement.specs.Internal.Call as spec };
ghost { use Rattle.x64_refinement.specs.Internal.Codegen as shared };
ghost { use Rattle.x64_refinement.specs.Internal.Frame };
ghost { from Rattle.x64_refinement.specs.Internal.Frame use Plan };
ghost { from RattleLemmas.Results use IfOk, OnOk };

use crate::codegen::Codegen;
use crate::frame::{Repr, at, padded};
use crate::long::values::write_constant;
use crate::refusal::Refusal;
use crate::signature::Passing;
use assembler::Instruction::Mov;
use assembler::Register::R11;
use assembler::Source::{Imm, Mem};
use assembler::{Condition, Register};
use mir::{Local, Operand, TermIndex};

pub fn local_address(pass: &mut Codegen<'_>, to: Register, local: Local) -> Result<(), Refusal>
    ensures { OnOk result (Emits pass.old pass.new (λ plan. spec.LocalAddress plan to local)) }
{
    let bytes = pass.local_bytes(to, local)?;
    pass.load_address(to, bytes);
    Ok(())
}

pub fn expect_suits(passing: Passing, repr: Repr) -> Result<(), Refusal>
    ensures { OnOk result (spec.Suits (passing_from passing) (repr_from repr)) }
{
    if passing != Passing::Address && passing != Passing::of(repr) {
        return Err(Refusal::IllTyped);
    }
    Ok(())
}

pub fn expect_result(passing: Passing, repr: Repr) -> Result<(), Refusal>
    ensures { OnOk result (spec.SuitsResult (passing_from passing) (repr_from repr)) }
{
    if passing != Passing::Address && passing != Passing::of_result(repr) {
        return Err(Refusal::IllTyped);
    }
    Ok(())
}

pub fn expect_argument(
    pass: &Codegen<'_>,
    passing: Passing,
    argument: Operand,
) -> Result<(), Refusal>
    ensures {
        OnOk result (
          (plan : Plan)
          → Agrees plan pass.now
          → spec.Suits (passing_from passing) (shared.operand_repr plan (operand_of argument)))
    }
{
    if let Passing::Address = passing {
        return Ok(());
    }
    expect_suits(passing, pass.operand_repr(argument)?)?;
    Ok(())
}

pub fn closed_argument(pass: &Codegen<'_>, argument: Operand) -> Result<Passing, Refusal>
    ensures {
        IfOk result λ it. (plan : Plan)
          → Agrees plan pass.now
          → (passing_from it ≡ Frame.passing_of (shared.operand_repr plan (operand_of argument)))
            × spec.IsClosed plan (shared.argument_repr plan (operand_of argument))
    }
{
    Ok(pass.closed_passing(pass.argument_repr(argument)?)?)
}

/// The register holds the address of a parameter, which may turn out to be a scalar.
pub fn load_if_lent(pass: &mut Codegen<'_>, repr: Repr, to: Register) -> Result<(), Refusal>
    ensures {
        OnOk result (Emits pass.old pass.new (λ plan. spec.LoadIfLent plan (repr_from repr) to))
    }
{
    match repr {
        Repr::Open(term) => load_unless_empty(pass, term, to)?,
        Repr::Fixed(..) => {}
        Repr::Unit | Repr::Scalar(_) => return Err(Refusal::IllTyped),
    }
    Ok(())
}

fn load_unless_empty(pass: &mut Codegen<'_>, term: TermIndex, to: Register) -> Result<(), Refusal>
    ensures {
        OnOk result
          (Emits pass.old pass.new (λ plan. spec.LoadIfLent plan (Frame.open_repr term) to))
    }
{
    let done = pass.asm.new_label();
    let to_done = done.label();

    pass.skip_unless_scalar(term, to_done)?;
    pass.jump_if(R11, Condition::Equal, Imm(0), to_done);
    pass.emit(Mov(to, Mem(at(to, 0))));
    pass.asm.bind(done);
    Ok(())
}

fn source_address(pass: &mut Codegen<'_>, to: Register, local: Local) -> Result<(), Refusal>
    ensures { OnOk result (Emits pass.old pass.new (λ plan. spec.SourceAddress plan to local)) }
{
    let bytes = pass.source_bytes(to, local)?;
    pass.load_address(to, bytes);
    Ok(())
}

pub fn address_of(pass: &mut Codegen<'_>, to: Register, argument: Operand) -> Result<(), Refusal>
    ensures emits {
        OnOk result (
          EmitsUsing pass.old pass.new
            (λ plan. spec.AddressOf plan pass.old.depth to (operand_of argument)))
    }
    ensures depth {
        OnOk result (
          (plan : Plan)
          → Agrees plan pass.old
          → pass.new.depth ≡ spec.address_depth plan pass.old.depth (operand_of argument))
    }
{
    if let Operand::Copy(local) = argument {
        pass.expect_there(local)?;
        source_address(pass, to, local)?;
        return Ok(());
    }
    constant_address(pass, pass.operand_repr(argument)?, to, argument)?;
    Ok(())
}

fn constant_address(
    pass: &mut Codegen<'_>,
    repr: Repr,
    to: Register,
    constant: Operand,
) -> Result<(), Refusal>
    requires { IsSmall repr }
    ensures emits {
        OnOk result (
          EmitsUsing pass.old pass.new (λ plan.
            spec.ConstantAddress plan (repr_from repr) pass.old.depth to (operand_of constant)))
    }
    ensures depth {
        OnOk result (
          (plan : Plan)
          → Agrees plan pass.old
          → pass.new.depth ≡ Frame.deeper pass.old.depth (spec.constant_size (repr_from repr)) 8)
    }
{
    match (repr, constant) {
        (Repr::Scalar(_), _) => {
            pass.load_scalar(to, constant)?;
            let bytes = pass.spill(to)?;
            pass.load_address(to, bytes);
        }
        (Repr::Unit, _) => temporary_address(pass, to, 0)?,
        (Repr::Fixed(size, _), Operand::Constant(_, bits)) => {
            filled_address(pass, to, repr, padded(size), bits as u128)?
        }
        (Repr::Fixed(size, _), Operand::WideConstant(_, bits)) => {
            filled_address(pass, to, repr, padded(size), bits)?
        }
        _ => return Err(Refusal::Unsupported),
    }
    Ok(())
}

fn filled_address(
    pass: &mut Codegen<'_>,
    to: Register,
    repr: Repr,
    size: u32,
    number: u128,
) -> Result<(), Refusal>
    ensures emits {
        OnOk result (
          EmitsUsing pass.old pass.new λ plan.
            let place = Frame.below Register.Rbp (Frame.deeper pass.old.depth size 8) in
            shared.Using plan (Frame.deeper pass.old.depth size 8) (
              When (Frame.is_long plan.shapes (repr_from repr)) (shared.WriteLong place number)
              ▹ shared.PutAddress to place))
    }
    ensures depth {
        OnOk result (
          (plan : Plan)
          → Agrees plan pass.old
          → pass.new.depth ≡ Frame.deeper pass.old.depth size 8)
    }
{
    let bytes = pass.temporary(size, 8)?;
    write_constant(pass, repr, bytes, number);
    pass.load_address(to, bytes);
    Ok(())
}

fn temporary_address(pass: &mut Codegen<'_>, to: Register, size: u32) -> Result<(), Refusal>
    ensures emits {
        OnOk result (
          EmitsUsing pass.old pass.new (λ plan.
            shared.Using plan (Frame.deeper pass.old.depth size 8) (
              shared.PutAddress to
                (Frame.below Register.Rbp (Frame.deeper pass.old.depth size 8)))))
    }
    ensures depth { OnOk result (pass.new.depth ≡ Frame.deeper pass.old.depth size 8) }
{
    let bytes = pass.temporary(size, 8)?;
    pass.load_address(to, bytes);
    Ok(())
}
