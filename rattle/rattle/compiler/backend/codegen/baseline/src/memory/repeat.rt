// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Fills an array with one value.

ghost { from Rattle.assembler.specs.Assembler use Binds, Is, RefersToLabel, ◌▹◌ };
ghost { from Rattle.assembler.specs.Labels use IsMade, open_labels };
ghost { from Rattle.assembler.specs.Machine use byte_count };
ghost {
  from Rattle.assembler.types use
    instruction-AluOp as AluOp, instruction-Condition as Condition,
    instruction-Instruction as Instruction, instruction-Register as Register,
    instruction-RelativeOp as RelativeOp, instruction-Source as Source
};
ghost { from Rattle.mir.specs.Meaning use operand_of };
ghost { from Rattle.x64_backend.specs.Statements.Arrays use FindsArray, array_repr };
ghost { from Rattle.x64_backend.specs.Emits use Adds, Agrees, Emits, EmitsUsing, WritesUsing };
ghost { from Rattle.x64_backend.specs.Labels use Leaves };
ghost { from Rattle.x64_backend.specs.Meaning use repr_from };
ghost { from Rattle.x64_refinement.specs.Internal.Codegen use Either, JumpWhen, Write, small };
ghost { from Rattle.x64_refinement.specs.Internal.Frame use Plan, above, local_repr };
ghost { use Rattle.x64_refinement.specs.Internal.Memory.Repeat as spec };
ghost { from RattleLemmas.Results use IfOk, OnOk };
ghost { from std.List use map };

use crate::call::address::local_address;
use crate::codegen::Codegen;
use crate::frame::{Repr, at, plus};
use crate::generic::SIZE;
use crate::refusal::Refusal;
use assembler::Instruction::*;
use assembler::Register::*;
use assembler::Source::{Imm, Mem, Reg};
use assembler::{
    Address, AluOp, Condition, Instruction, Register, RelativeOp, Source, Unbound, Width,
};
use mir::{List, Local, Operand};
use object::Runtime;

/// An array within this and the next has each element written in line.
const MOST_WRITTEN_BYTES: u32 = 128;

const MOST_WRITTEN_ELEMENTS: u32 = 16;

/// Where an array is.
#[derive(Clone, Copy)]
pub enum Array {
    Local(Local),
    /// The word that has its address.
    Behind(Address, Repr),
}

impl<'a> Codegen<'a> {
    pub fn repeat(&mut self, local: Local, mut operands: List<'_, Operand>) -> Result<(), Refusal>
        ensures {
            OnOk result (
              EmitsUsing self.old self.new
                (λ plan. spec.RepeatCode plan self.old.depth local (map operand_of operands)))
        }
    {
        let Some(value) = operands.next() else {
            return Err(Refusal::IllTyped);
        };

        // Such a constant is uninitialized, so this only checks its type.
        if self.is_open_constant(value) {
            self.expect_kept(local)?;
            self.write(at(Rdi, 0), value)?;
            return Ok(());
        }
        if has_equal_bytes(self.operand_repr(value)?, value) {
            fill_bytes(self, Array::Local(local), value)?;
            return Ok(());
        }
        write_or_copy(self, local, value)?;
        Ok(())
    }

    fn is_open_constant(&self, operand: Operand) -> bool
        ensures {
            (plan : Plan)
            → Agrees plan self.now
            → result ≡ spec.is_open_constant plan (operand_of operand)
        }
    {
        match operand {
            Operand::Copy(_) => false,
            Operand::Constant(ty, _) | Operand::WideConstant(ty, _) => is_open(self.repr(ty)),
        }
    }

    /// Writes the last element, and then doubles what is filled until it reaches the start.
    fn fill_from_end(
        &mut self,
        array: Array,
        value: Operand,
        start: Unbound,
        done: Unbound,
    ) -> Result<(), Refusal>
        requires made { (start < done) × IsMade self.old.asm done }
        requires open { (rest : _) × (open_labels self.old.asm.labels ≡ done ∷ start ∷ rest) }
        ensures labels {
            OnOk result (
              (rest : _)
              → open_labels self.old.asm.labels ≡ done ∷ start ∷ rest
              → Leaves self.old.asm self.new.asm rest)
        }
        ensures points { OnOk result (self.new.resume_points ≡ self.old.resume_points) }
        ensures writes {
            OnOk result (
              WritesUsing self.old self.new λ plan.
                spec.LoadSize plan Register.Rcx (array_repr plan array)
                ▹ JumpWhen Register.Rcx Condition.Equal (small 0) done
                ▹ spec.WriteLast plan self.old.depth (FindsArray plan array) (operand_of value)
                ▹ Binds start
                ▹ JumpWhen Register.Rcx Condition.Equal (small 0) done
                ▹ spec.CopyFilled plan self.old.depth
                    (array_repr plan array)
                    (FindsArray plan array)
                ▹ RefersToLabel RelativeOp.Jump start
                ▹ Binds done)
        }
    {
        let to_start = start.label();
        let to_done = done.label();
        let depth = self.depth;
        self.load_size(Rcx, repr_of(self, array)?)?;
        self.jump_if(Rcx, Condition::Equal, Imm(0), to_done);
        self.write_last(array, value)?;
        self.free_temporaries(depth);

        self.asm.bind(start);
        self.jump_if(Rcx, Condition::Equal, Imm(0), to_done);
        copy_filled(self, array)?;
        self.asm.jump(RelativeOp::Jump, to_start);
        self.asm.bind(done);
        Ok(())
    }

    /// Writes the element that ends `rcx` bytes into the array, and leaves its start there.
    fn write_last(&mut self, array: Array, value: Operand) -> Result<(), Refusal>
        ensures {
            OnOk result (
              EmitsUsing self.old self.new λ plan.
                spec.WriteLast plan self.old.depth (FindsArray plan array) (operand_of value))
        }
    {
        self.load_size(Rax, self.operand_repr(value)?)?;
        self.emit(Alu(AluOp::Sub, Rcx, Reg(Rax)));

        let left = self.spill(Rcx)?;
        write_element(self, array, value, left)?;
        Ok(())
    }

    pub fn load_size(&mut self, to: Register, repr: Repr) -> Result<(), Refusal>
        ensures {
            OnOk result (Emits self.old self.new (λ plan. spec.LoadSize plan to (repr_from repr)))
        }
    {
        match repr {
            Repr::Unit => self.load_word(to, 0),
            Repr::Scalar(scalar) => self.load_word(to, bytes_in(scalar.width())),
            Repr::Fixed(size, _) => self.load_word(to, size as u64),
            Repr::Open(term) => {
                self.load_table(to, term)?;
                self.emit(Mov(to, Mem(at(to, SIZE))));
            }
        }
        Ok(())
    }
}

fn write_or_copy(pass: &mut Codegen<'_>, local: Local, value: Operand) -> Result<(), Refusal>
    ensures {
        OnOk result (
          EmitsUsing pass.old pass.new λ plan.
            Either (spec.WriteFew plan local (operand_of value) (local_repr plan local)) (
              spec.FillArray plan pass.old.depth
                (local_repr plan local)
                (spec.FindArray plan local)
                (operand_of value)))
    }
{
    let size = fixed_size(pass.operand_repr(value)?);
    if let Repr::Fixed(total, _) = pass.operand_repr(Operand::Copy(local))? {
        if size > 0 && total <= MOST_WRITTEN_BYTES && total / size <= MOST_WRITTEN_ELEMENTS {
            write_each(pass, local, value, size, total / size)?;
            return Ok(());
        }
    }
    fill_array(pass, Array::Local(local), value)?;
    Ok(())
}

fn write_each(
    pass: &mut Codegen<'_>,
    local: Local,
    value: Operand,
    size: u32,
    count: u32,
) -> Result<(), Refusal>
    requires { count * size ≤ 128 }
    ensures {
        OnOk result (
          Emits pass.old pass.new (λ plan. spec.WriteEach plan local (operand_of value) size count))
    }
{
    let array = pass.local_home(local)?.address;
    for index in 0..count {
        pass.write(plus(array, index * size), value)?;
    }
    Ok(())
}

fn fixed_size(repr: Repr) -> u32
    ensures { result ≡ spec.fixed_size (repr_from repr) }
{
    match repr {
        Repr::Scalar(scalar) => bytes_in(scalar.width()) as u32,
        Repr::Fixed(size, _) => size,
        Repr::Unit | Repr::Open(_) => 0,
    }
}

/// Fills an array that is not a local.
pub fn repeat_at(pass: &mut Codegen<'_>, array: Array, value: Operand) -> Result<(), Refusal>
    ensures {
        OnOk result (
          EmitsUsing pass.old pass.new λ plan.
            spec.RepeatAt plan pass.old.depth
              (array_repr plan array)
              (FindsArray plan array)
              (operand_of value))
    }
{
    if pass.is_open_constant(value) {
        return Err(Refusal::Unsupported);
    }
    if has_equal_bytes(pass.operand_repr(value)?, value) {
        fill_bytes(pass, array, value)?;
        return Ok(());
    }
    fill_array(pass, array, value)?;
    Ok(())
}

fn repr_of(pass: &Codegen<'_>, array: Array) -> Result<Repr, Refusal>
    ensures {
        IfOk result
          λ it. (plan : Plan) → Agrees plan pass.now → repr_from it ≡ array_repr plan array
    }
{
    match array {
        Array::Local(local) => Ok(pass.operand_repr(Operand::Copy(local))?),
        Array::Behind(_, repr) => Ok(repr),
    }
}

/// Puts the array's address in `rdi`.
fn find(pass: &mut Codegen<'_>, array: Array) -> Result<(), Refusal>
    ensures { OnOk result (Emits pass.old pass.new λ plan. FindsArray plan array) }
{
    match array {
        Array::Local(local) => local_address(pass, Rdi, local)?,
        Array::Behind(word, _) => pass.emit(Mov(Rdi, Mem(word))),
    }
    Ok(())
}

fn fill_array(pass: &mut Codegen<'_>, array: Array, value: Operand) -> Result<(), Refusal>
    ensures {
        OnOk result (
          EmitsUsing pass.old pass.new λ plan.
            spec.FillArray plan pass.old.depth
              (array_repr plan array)
              (FindsArray plan array)
              (operand_of value))
    }
{
    let start = pass.asm.new_label();
    let done = pass.asm.new_label();
    pass.fill_from_end(array, value, start, done)?;
    Ok(())
}

/// Copies filled elements to just below those that start at offset `rcx`, as many as there are or
/// as fit, and leaves the new start there.
fn copy_filled(pass: &mut Codegen<'_>, array: Array) -> Result<(), Refusal>
    ensures {
        OnOk result (
          EmitsUsing pass.old pass.new λ plan.
            spec.CopyFilled plan pass.old.depth (array_repr plan array) (FindsArray plan array))
    }
{
    pass.load_size(Rdx, repr_of(pass, array)?)?;
    take_next_part(pass);

    let left = pass.spill(Rcx)?;
    copy_part(pass, array, left)?;
    Ok(())
}

fn take_next_part(pass: &mut Codegen<'_>)
    ensures { Adds pass.old pass.new spec.TakeNextPart }
{
    pass.emit(Alu(AluOp::Sub, Rdx, Reg(Rcx)));
    pass.emit(Alu(AluOp::Cmp, Rcx, Reg(Rdx)));
    pass.emit(Cmov(Condition::Below, Rdx, Rcx));
    pass.emit(Alu(AluOp::Sub, Rcx, Reg(Rdx)));
}

/// Copies `rdx` bytes to offset `rcx` from just above, and reloads that from where it was saved.
fn copy_part(pass: &mut Codegen<'_>, array: Array, left: Address) -> Result<(), Refusal>
    ensures {
        OnOk result
          (Emits pass.old pass.new λ plan. spec.CopyPart plan (FindsArray plan array) left)
    }
{
    find(pass, array)?;
    pass.emit(Alu(AluOp::Add, Rdi, Reg(Rcx)));
    pass.emit(Mov(Rsi, Reg(Rdi)));
    pass.emit(Alu(AluOp::Add, Rsi, Reg(Rdx)));
    pass.call_runtime(Runtime::Copy);
    pass.emit(Mov(Rcx, Mem(left)));
    Ok(())
}

/// For a scalar whose bytes are all the same.
fn fill_bytes(pass: &mut Codegen<'_>, array: Array, value: Operand) -> Result<(), Refusal>
    ensures {
        OnOk result (
          Emits pass.old pass.new λ plan.
            spec.FillBytes plan (array_repr plan array) (FindsArray plan array) (operand_of value))
    }
{
    pass.load_size(Rdx, repr_of(pass, array)?)?;
    pass.load_scalar(Rsi, value)?;
    pass.emit(ZeroExtend(Rsi, Width::Bits8));

    find(pass, array)?;
    pass.call_runtime(Runtime::Fill);
    Ok(())
}

fn has_equal_bytes(repr: Repr, value: Operand) -> bool
    ensures { result ≡ spec.has_equal_bytes (repr_from repr) (operand_of value) }
{
    let Repr::Scalar(scalar) = repr else {
        return false;
    };
    bytes_in(scalar.width()) == 1 || is_zero(value)
}

fn is_zero(value: Operand) -> bool
    ensures { result ≡ spec.is_zero (operand_of value) }
{
    match value {
        Operand::Copy(_) => false,
        Operand::Constant(_, bits) => bits == 0,
        Operand::WideConstant(_, bits) => bits == 0,
    }
}

/// Writes the element at offset `rcx`, and reloads that from where it was saved.
fn write_element(
    pass: &mut Codegen<'_>,
    array: Array,
    value: Operand,
    left: Address,
) -> Result<(), Refusal>
    ensures {
        OnOk result (
          Emits pass.old pass.new λ plan.
            FindsArray plan array
            ▹ Is (Instruction.Alu AluOp.Add Register.Rdi (Source.Reg Register.Rcx))
            ▹ Write plan (above Register.Rdi 0) (operand_of value)
            ▹ Is (Instruction.Mov Register.Rcx (Source.Mem left)))
    }
{
    find(pass, array)?;
    pass.emit(Alu(AluOp::Add, Rdi, Reg(Rcx)));
    pass.write(at(Rdi, 0), value)?;

    pass.emit(Mov(Rcx, Mem(left)));
    Ok(())
}

fn is_open(repr: Repr) -> bool
    ensures { result ≡ spec.is_open (repr_from repr) }
{
    match repr {
        Repr::Open(_) => true,
        Repr::Unit | Repr::Scalar(_) | Repr::Fixed(..) => false,
    }
}

fn bytes_in(width: Width) -> u64
    ensures { result ≡ byte_count width }
{
    match width {
        Width::Bits8 => 1,
        Width::Bits16 => 2,
        Width::Bits32 => 4,
        Width::Bits64 => 8,
    }
}
