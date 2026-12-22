// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Moves values between locals and memory.
//!
//! A source's base is `rsi` or `rbp`, and a destination's is `rdi` or `rbp`.

ghost { from Rattle.assembler.specs.Machine use byte_count };
ghost { from Rattle.mir.specs.Meaning use operand_of, term_of, ty_of };
ghost { from Rattle.x64_backend.specs.Bounds use CanAdd, IsNear };
ghost { from Rattle.x64_backend.specs.Emits use Adds, Agrees, Emits };
ghost { from Rattle.x64_backend.specs.Places use CopyRest };
ghost { use Rattle.x64_refinement.specs.Internal.Codegen as spec };
ghost {
  from Rattle.x64_refinement.specs.Internal.Frame use
    Plan, fixed_repr, largest_fixed, local_repr, open_repr
};
ghost { from Rattle.x64_refinement.specs.Internal.Prologue use is_open };
ghost { from RattleLanguage.Syntax use maybe_uninit, type_term };
ghost { from RattleLemmas.Results use IfOk, OnOk };
ghost { from native.List use get_elem? as get_elem__ };
ghost { from std.List use map };
ghost { from std.Option use some };

pub mod bulk;
mod loans;
pub mod repeat;
pub mod routines;

use crate::codegen::Codegen;
use crate::frame::{Repr, at, plus};
use crate::long::values::write_constant;
use crate::refusal::Refusal;
use assembler::Instruction::*;
use assembler::Register::*;
use assembler::Source::{Imm, Mem};
use assembler::{Address, Register, Width};
use layout::ShapeId;
use mir::{List, Local, Operand, Term, TermIndex, Ty};
use object::Runtime;

impl<'a> Codegen<'a> {
    /// Assigns the value at an address to a local.
    pub fn read(&mut self, local: Local, from: Address) -> Result<(), Refusal>
        requires { IsNear from }
        ensures emits { OnOk result (Emits self.old self.new (λ plan. spec.Read plan local from)) }
        ensures tables {
            OnOk result (
              (plan : Plan)
              → Agrees plan self.old
              → is_open (local_repr plan local) ≡ false
              → self.new.table ≡ self.old.table)
        }
    {
        let home = self.local_home(local)?;

        match home.repr {
            Repr::Unit => {}
            Repr::Scalar(scalar) => {
                self.emit(Load(Rax, scalar.width(), from));
                self.extend_if_signed(scalar);
                self.store(home.address, Rax);
            }
            Repr::Fixed(size, _) => self.copy_fixed(home.address, from, size),
            Repr::Open(term) => {
                self.load_buffer(Rdi, local)?;
                self.copy_open(at(Rdi, 0), from, term)?;
            }
        }
        Ok(())
    }

    /// Writes an operand's value at an address.
    pub fn write(&mut self, to: Address, operand: Operand) -> Result<(), Refusal>
        requires { IsNear to }
        ensures {
            OnOk result (Emits self.old self.new (λ plan. spec.Write plan to (operand_of operand)))
        }
    {
        match self.operand_repr(operand)? {
            Repr::Unit => {}
            Repr::Scalar(scalar) => {
                self.load_scalar(Rax, operand)?;
                self.emit(Store(scalar.width(), to, Rax));
            }
            Repr::Fixed(size, shape) => self.write_fixed(size, shape, to, operand)?,
            Repr::Open(term) => self.write_open(term, to, operand)?,
        }
        Ok(())
    }

    fn write_fixed(
        &mut self,
        size: u32,
        shape: ShapeId,
        to: Address,
        operand: Operand,
    ) -> Result<(), Refusal>
        requires { IsNear to × size ≤ largest_fixed }
        ensures {
            OnOk result (
              Emits self.old self.new
                (λ plan. spec.WriteAs plan (fixed_repr size shape) to (operand_of operand)))
        }
    {
        let repr = Repr::Fixed(size, shape);

        match operand {
            Operand::Copy(local) => self.copy_fixed(to, self.local_home(local)?.address, size),
            Operand::Constant(_, bits) => write_constant(self, repr, to, bits as u128),
            Operand::WideConstant(_, bits) => write_constant(self, repr, to, bits),
        }
        Ok(())
    }

    fn write_open(&mut self, term: TermIndex, to: Address, operand: Operand) -> Result<(), Refusal>
        ensures {
            OnOk result (
              Emits self.old self.new
                (λ plan. spec.WriteAs plan (open_repr term) to (operand_of operand)))
        }
    {
        match operand {
            Operand::Copy(local) => {
                self.load_buffer(Rsi, local)?;
                self.copy_open(to, at(Rsi, 0), term)?;
            }
            Operand::Constant(..) | Operand::WideConstant(..) => self.expect_maybe_uninit(term)?,
        }
        Ok(())
    }

    pub fn expect_maybe_uninit(&self, term: TermIndex) -> Result<(), Refusal>
        ensures {
            OnOk result ((plan : Plan) → Agrees plan self.now → spec.IsMaybeUninit plan term)
        }
    {
        let Some(position) = term.checked_sub(self.generics.parameter_count()) else {
            return Err(Refusal::IllTyped);
        };
        maybe_uninit_at(self.generics.terms(), position)?;
        Ok(())
    }

    fn copy_fixed(&mut self, to: Address, from: Address, size: u32)
        requires { IsNear to × IsNear from × size ≤ largest_fixed }
        ensures { Adds self.old self.new (spec.CopyFixed to from size) }
    {
        if size <= limits::MAX_UNROLLED_COPY_BYTES {
            return self.copy_unrolled(to, from, size);
        }

        self.emit(Mov(Rdx, Imm(size as i32)));
        self.call_copy(to, from);
    }

    /// Copies with the widest moves that fit.
    fn copy_unrolled(&mut self, to: Address, from: Address, size: u32)
        requires { CanAdd to size × CanAdd from size }
        ensures { Adds self.old self.new (CopyRest to from size 0) }
    {
        let mut done = 0;
        while done < size {
            let (width, bytes) = widest(size - done);
            self.emit(Load(Rax, width, plus(from, done)));
            self.emit(Store(width, plus(to, done), Rax));
            done += bytes;
        }
    }

    /// The type is a local's, so it is already laid out.
    fn copy_open(&mut self, to: Address, from: Address, term: TermIndex) -> Result<(), Refusal>
        ensures { OnOk result (Emits self.old self.new (λ plan. spec.CopyOpen plan to from term)) }
    {
        self.load_table(Rdx, term)?;
        self.emit(Mov(Rdx, Mem(at(Rdx, crate::generic::SIZE))));
        self.call_copy(to, from);
        Ok(())
    }

    pub fn call_copy(&mut self, to: Address, from: Address)
        ensures { Adds self.old self.new (spec.CallCopy to from) }
    {
        self.load_address(Rdi, to);
        self.load_address(Rsi, from);
        self.call_runtime(Runtime::Copy);
    }

    pub fn load_address(&mut self, to: Register, address: Address)
        ensures { Adds self.old self.new (spec.PutAddress to address) }
    {
        if !is_just(to, address) {
            self.emit(Lea(to, address));
        }
    }
}

/// The type inside a term, which has to be a `MaybeUninit`.
fn maybe_uninit_at(terms: List<'_, Term<'_>>, position: u32) -> Result<Ty, Refusal>
    ensures {
        IfOk result λ it.
          get_elem__ (map term_of terms) position ≡ some (type_term (maybe_uninit (ty_of it)))
    }
{
    let mut left = position;

    for term in terms {
        if left == 0 {
            let Term::MaybeUninit(inner) = term else {
                return Err(Refusal::IllTyped);
            };
            return Ok(inner);
        }
        left -= 1;
    }
    Err(Refusal::IllTyped)
}

fn widest(left: u32) -> (Width, u32)
    ensures width { result.0 ≡ spec.widest left }
    ensures bytes { result.1 ≡ byte_count result.0 }
    ensures fits { 1 ≤ result.1 × (1 ≤ left → result.1 ≤ left) }
{
    match left {
        0 | 1 => (Width::Bits8, 1),
        2 | 3 => (Width::Bits16, 2),
        4..=7 => (Width::Bits32, 4),
        _ => (Width::Bits64, 8),
    }
}

fn is_just(register: Register, address: Address) -> bool
    ensures { result ≡ spec.is_just register address }
{
    address.offset == 0 && address.base as u8 == register as u8
}
