// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A large value that the next statement stores or returns, built where it goes.
//!
//! MIR computes a value in a local and then copies it out. If nothing else uses the local, it
//! gets no room in the frame, and the two statements are compiled as one.

ghost { from Rattle.assembler.specs.Assembler use Is };
ghost { from Rattle.assembler.types use instruction-Register as Register };
ghost { from Rattle.mir.specs.Bodies use statement_of };
ghost { from Rattle.mir.specs.Meaning use function_ref_of, operand_of, place_of, rvalue_of };
ghost { from Rattle.x64_backend.specs.Emits use Adds, Agrees, Emits, EmitsUsing };
ghost { from Rattle.x64_backend.specs.Statements.Forms use IsOnResult };
ghost { from Rattle.x64_backend.specs.Meaning use repr_from };
ghost { from Rattle.x64_refinement.specs.Internal.Call use CallInto };
ghost { use Rattle.x64_refinement.specs.Internal.Frame };
ghost {
  from Rattle.x64_refinement.specs.Internal.Frame use
    Plan, is_fixed, largest_fixed, source_repr, type_repr
};
ghost { from Rattle.x64_refinement.specs.Internal.Place use InSource, described };
ghost { use Rattle.x64_refinement.specs.Internal.Statement.Placed as spec };
ghost { from RattleLemmas.Results use IfOk, OnOk };
ghost { from std.List use map };

use crate::call::count_of;
use crate::codegen::Codegen;
use crate::frame::{RESULT, Repr, at, padded};
use crate::function::has_shape;
use crate::generic::is_empty;
use crate::memory::repeat::{Array, repeat_at};
use crate::place::describe;
use crate::place::tag::write_any_tag;
use crate::refusal::Refusal;
use assembler::Instruction::{Lea, Mov};
use assembler::Register::{R11, Rdi, Rdx, Rsi};
use assembler::Source::{Imm, Mem};
use assembler::{Address, Instruction, RelativeOp};
use limits::MAX_OFFSET;
use mir::{FunctionRef, Intrinsic, List, Local, Operand, Place, Rvalue, Statement};
use object::Symbol;

pub fn build_behind(
    pass: &mut Codegen<'_>,
    local: Local,
    rvalue: Rvalue<'_>,
    place: Place<'_>,
    source: Operand,
) -> Result<(), Refusal>
    ensures {
        OnOk result (
          EmitsUsing pass.old pass.new λ plan.
            spec.BuildBehind plan pass.old.depth local
              (rvalue_of rvalue)
              (place_of place)
              (operand_of source))
    }
{
    let (Operand::Copy(pointer), Operand::Copy(stored)) = (place.pointer, source) else {
        return Err(Refusal::Unsupported);
    };
    if stored != local || !pass.is_placed(local) || is_result(pass, local)? {
        return Err(Refusal::Unsupported);
    }
    if place.projections.len() > 0 || !has_shape(place.ty, pass.layouts()) {
        return Err(Refusal::Unsupported);
    }
    let word = pass.readable_home(pointer)?;
    build(pass, local, word, rvalue)?;
    Ok(())
}

pub fn call_behind(
    pass: &mut Codegen<'_>,
    local: Local,
    callee: FunctionRef<'_>,
    arguments: List<'_, Operand>,
    place: Place<'_>,
    source: Operand,
) -> Result<(), Refusal>
    ensures {
        OnOk result (
          EmitsUsing pass.old pass.new λ plan.
            spec.CallBehind plan pass.old.depth local
              (function_ref_of callee)
              (map operand_of arguments)
              (place_of place)
              (operand_of source))
    }
{
    let (Operand::Copy(pointer), Operand::Copy(stored)) = (place.pointer, source) else {
        return Err(Refusal::Unsupported);
    };
    if stored != local || !pass.is_placed(local) || is_result(pass, local)? {
        return Err(Refusal::Unsupported);
    }
    if place.projections.len() > 0 || !has_shape(place.ty, pass.layouts()) {
        return Err(Refusal::Unsupported);
    }
    let word = pass.readable_home(pointer)?;
    call_aside(pass, local, callee, arguments, word)?;
    Ok(())
}

fn call_aside(
    pass: &mut Codegen<'_>,
    local: Local,
    callee: FunctionRef<'_>,
    arguments: List<'_, Operand>,
    word: Address,
) -> Result<(), Refusal>
    ensures {
        OnOk result (
          EmitsUsing pass.old pass.new λ plan.
            spec.CallAside plan pass.old.depth
              (type_repr plan local)
              local
              (function_ref_of callee)
              (map operand_of arguments)
              word)
    }
{
    let Repr::Fixed(size, _) = pass.type_repr(local)? else {
        return Err(Refusal::Unsupported);
    };
    if size <= 56 {
        return Err(Refusal::Unsupported);
    }
    let temporary = pass.temporary(padded(size), 8)?;
    call_into(pass, local, Lea(R11, temporary), callee, arguments)?;
    copy_to(pass, word, size, temporary);
    Ok(())
}

pub fn build_result(
    pass: &mut Codegen<'_>,
    local: Local,
    rvalue: Rvalue<'_>,
    source: Operand,
) -> Result<(), Refusal>
    ensures {
        OnOk result (
          EmitsUsing pass.old pass.new λ plan.
            spec.BuildResult plan pass.old.depth local (rvalue_of rvalue) (operand_of source))
    }
{
    let Operand::Copy(returned) = source else {
        return Err(Refusal::Unsupported);
    };
    if returned != local || !pass.is_placed(local) {
        return Err(Refusal::Unsupported);
    }
    if !fits_result(pass, local)? {
        return Err(Refusal::Unsupported);
    }
    fill_result(pass, local, rvalue)?;
    pass.leave();
    Ok(())
}

pub fn call_result(
    pass: &mut Codegen<'_>,
    local: Local,
    callee: FunctionRef<'_>,
    arguments: List<'_, Operand>,
    source: Operand,
) -> Result<(), Refusal>
    ensures {
        OnOk result (
          EmitsUsing pass.old pass.new λ plan.
            spec.CallResult plan pass.old.depth local
              (function_ref_of callee)
              (map operand_of arguments)
              (operand_of source))
    }
{
    let Operand::Copy(returned) = source else {
        return Err(Refusal::Unsupported);
    };
    if returned != local || !pass.is_placed(local) {
        return Err(Refusal::Unsupported);
    }
    if !fits_result(pass, local)? {
        return Err(Refusal::Unsupported);
    }
    call_into(pass, local, Mov(R11, Mem(RESULT)), callee, arguments)?;
    pass.leave();
    Ok(())
}

pub fn set_or_returned(statement: &Statement<'_>) -> Option<Local> {
    match statement {
        Statement::Assign(local, _)
        | Statement::Call(local, ..)
        | Statement::Return(Operand::Copy(local)) => Some(*local),
        _ => None,
    }
}

/// A statement on the variable that stays in the caller's place for the result.
pub fn on_result(pass: &mut Codegen<'_>, statement: Statement<'_>) -> Result<(), Refusal>
    ensures form { OnOk result (IsOnResult (statement_of statement)) }
    ensures emits {
        OnOk result (
          EmitsUsing pass.old pass.new
            λ plan. spec.OnResult plan pass.old.depth (statement_of statement))
    }
{
    match statement {
        Statement::Assign(local, rvalue) => {
            expect_result(pass, local)?;
            fill_result(pass, local, rvalue)?;
        }
        Statement::Call(local, callee, arguments) => {
            expect_result(pass, local)?;
            call_into(pass, local, Mov(R11, Mem(RESULT)), callee, arguments)?;
        }
        Statement::Return(Operand::Copy(local)) => {
            expect_result(pass, local)?;
            pass.leave();
        }
        _ => return Err(Refusal::Unsupported),
    }
    Ok(())
}

fn expect_result(pass: &Codegen<'_>, local: Local) -> Result<(), Refusal>
    ensures {
        OnOk result ((plan : Plan) → Agrees plan pass.now → Frame.is_result plan local ≡ true)
    }
{
    if !is_result(pass, local)? {
        return Err(Refusal::Unsupported);
    }
    Ok(())
}

pub fn is_result(pass: &Codegen<'_>, local: Local) -> Result<bool, Refusal>
    ensures {
        IfOk result λ it. (plan : Plan) → Agrees plan pass.now → it ≡ Frame.is_result plan local
    }
{
    let is_away = pass.frame.entry(local)?.is_away;
    let is_first = local as usize == pass.parameters;
    Ok(is_away & is_first & fits_result(pass, local)?)
}

fn fits_result(pass: &Codegen<'_>, local: Local) -> Result<bool, Refusal>
    ensures {
        IfOk result λ it. (plan : Plan) → Agrees plan pass.now → it ≡ Frame.fits_result plan local
    }
{
    Ok(are_as_large(pass.returned, pass.type_repr(local)?))
}

fn are_as_large(a: Repr, b: Repr) -> bool
    ensures { result ≡ Frame.are_as_large (repr_from a) (repr_from b) }
{
    match (a, b) {
        (Repr::Fixed(first, _), Repr::Fixed(second, _)) => first == second && first > 64,
        _ => false,
    }
}

fn call_into(
    pass: &mut Codegen<'_>,
    local: Local,
    point: Instruction,
    callee: FunctionRef<'_>,
    arguments: List<'_, Operand>,
) -> Result<(), Refusal>
    ensures {
        OnOk result (
          EmitsUsing pass.old pass.new λ plan.
            CallInto plan pass.old.depth local
              (Is point)
              (function_ref_of callee)
              (map operand_of arguments))
    }
{
    let FunctionRef::Function(id, generic_args) = callee else {
        return Err(Refusal::Unsupported);
    };
    let count = count_of(&arguments);
    if !is_empty(&generic_args) || count > MAX_OFFSET as usize / 16 {
        return Err(Refusal::Unsupported);
    }

    pass.make_room(count);
    pass.pass_each_closed(local, arguments)?;
    pass.emit(point);
    pass.asm.refer(RelativeOp::Call, Symbol::Function(id));
    pass.free_room(count);
    Ok(())
}

fn fill_result(pass: &mut Codegen<'_>, local: Local, rvalue: Rvalue<'_>) -> Result<(), Refusal>
    ensures {
        OnOk result (
          EmitsUsing pass.old pass.new λ plan.
            spec.ResultAs plan pass.old.depth (type_repr plan local) (rvalue_of rvalue))
    }
{
    let Repr::Fixed(size, _) = pass.type_repr(local)? else {
        return Err(Refusal::Unsupported);
    };
    match rvalue {
        Rvalue::Load(place) => {
            let from = pass.place(Rsi, place, true)?;
            copy_to(pass, RESULT, size, from);
        }
        Rvalue::Construct(..) | Rvalue::Intrinsic(..) | Rvalue::Extract(..) => {
            build(pass, local, RESULT, rvalue)?
        }
        _ => return Err(Refusal::Unsupported),
    }
    Ok(())
}

fn copy_to(pass: &mut Codegen<'_>, word: Address, size: u32, from: Address)
    requires { size ≤ largest_fixed }
    ensures { Adds pass.old pass.new (spec.CopyTo word size from) }
{
    pass.emit(Mov(Rdi, Mem(word)));
    pass.emit(Mov(Rdx, Imm(size as i32)));
    pass.call_copy(at(Rdi, 0), from);
}

fn extract(
    pass: &mut Codegen<'_>,
    word: Address,
    size: u32,
    whole: Local,
    variant: u32,
    index: u32,
) -> Result<(), Refusal>
    requires { size ≤ largest_fixed }
    ensures emits {
        OnOk result (
          Emits pass.old pass.new
            λ plan. InSource plan Register.Rsi whole variant index (spec.CopyTo word size))
    }
    ensures fixed {
        OnOk result
          ((plan : Plan) → Agrees plan pass.old → is_fixed (source_repr plan whole) ≡ true)
    }
{
    let Repr::Fixed(..) = pass.source_repr(whole)? else {
        return Err(Refusal::Unsupported);
    };
    let (start, ty) = pass.open_source(Rsi, whole)?;
    let (from, _) = pass.field(start, ty, variant, index as u64)?;
    copy_to(pass, word, size, from);
    Ok(())
}

/// Builds the value at the address in `word`.
fn build(
    pass: &mut Codegen<'_>,
    local: Local,
    word: Address,
    rvalue: Rvalue<'_>,
) -> Result<(), Refusal>
    ensures {
        OnOk result (
          EmitsUsing pass.old pass.new λ plan.
            spec.BuildAs plan pass.old.depth (type_repr plan local) word (rvalue_of rvalue))
    }
{
    let repr = pass.type_repr(local)?;
    let Repr::Fixed(size, _) = repr else {
        return Err(Refusal::Unsupported);
    };
    if size == 0 {
        return Err(Refusal::Unsupported);
    }
    match rvalue {
        Rvalue::Construct(_, variant, fields) => construct(pass, local, word, variant, fields)?,
        Rvalue::Intrinsic(Intrinsic::Repeat(_), mut operands) => {
            let Some(value) = operands.next() else {
                return Err(Refusal::IllTyped);
            };
            repeat_at(pass, Array::Behind(word, repr), value)?
        }
        Rvalue::Extract(Operand::Copy(whole), variant, index) => {
            extract(pass, word, size, whole, variant, index)?
        }
        _ => return Err(Refusal::Unsupported),
    }
    Ok(())
}

fn construct(
    pass: &mut Codegen<'_>,
    local: Local,
    word: Address,
    variant: u32,
    fields: List<'_, Operand>,
) -> Result<(), Refusal>
    ensures {
        OnOk result (
          Emits pass.old pass.new λ plan.
            spec.ConstructAt plan word
              (described (type_repr plan local))
              variant
              (map operand_of fields))
    }
{
    write_fields(pass, local, word, variant, fields)?;
    pass.emit(Mov(Rsi, Mem(word)));
    let whole = describe(pass.type_repr(local)?);
    write_any_tag(pass, at(Rsi, 0), whole, variant)?;
    Ok(())
}

fn write_fields(
    pass: &mut Codegen<'_>,
    local: Local,
    word: Address,
    variant: u32,
    mut fields: List<'_, Operand>,
) -> Result<(), Refusal>
    ensures {
        OnOk result (
          Emits pass.old pass.new λ plan.
            spec.FieldsAt plan word
              (described (type_repr plan local))
              variant
              (map operand_of fields)
              0)
    }
{
    let count = fields.len();

    while let Some(value) = fields.next() {
        let index = count - fields.len() - 1;
        write_field(pass, local, word, variant, index as u64, value)?;
    }
    Ok(())
}

fn write_field(
    pass: &mut Codegen<'_>,
    local: Local,
    word: Address,
    variant: u32,
    index: u64,
    value: Operand,
) -> Result<(), Refusal>
    ensures {
        OnOk result (
          Emits pass.old pass.new λ plan.
            spec.FieldAt plan word
              (described (type_repr plan local))
              variant index
              (operand_of value))
    }
{
    pass.emit(Mov(Rdi, Mem(word)));
    let whole = describe(pass.type_repr(local)?);
    let (to, _) = pass.field(at(Rdi, 0), whole, variant, index)?;
    pass.write(to, value)?;
    Ok(())
}
