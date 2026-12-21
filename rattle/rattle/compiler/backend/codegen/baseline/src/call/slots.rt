// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where each word of a call's arguments goes.

ghost { from Rattle.assembler.types use instruction-Register as Register };
ghost { from Rattle.limits.specs.TheConstants use MAX_OFFSET };
ghost { from Rattle.x64_backend.specs.Meaning use passing_from };
ghost { from Rattle.x64_backend.specs.Frames.Slots use slot_from, stack_place, taken_from };
ghost { use Rattle.x64_refinement.specs.Convention };
ghost { use Rattle.x64_refinement.specs.Internal.Call as spec };
ghost { from Rattle.x64_refinement.specs.Internal.Frame use above };

use crate::frame::at;
use crate::signature::Passing;
use assembler::Register::*;
use assembler::Xmm::*;
use assembler::{Address, Register, Xmm};
use limits::MAX_OFFSET;

/// Each kind is numbered from zero.
#[derive(Clone, Copy)]
pub enum Slot {
    Word(u32),
    Float(u32),
    Stack(u32),
}

/// Hands out a call's slots in order.
#[derive(Clone, Copy)]
pub struct Slots {
    words: u32,
    floats: u32,
    stack: u32,
}

impl Slots {
    pub fn new() -> Slots
        ensures { taken_from result ≡ Convention.none_taken }
    {
        Slots {
            words: 0,
            floats: 0,
            stack: 0,
        }
    }

    pub fn next(&mut self, passing: Passing) -> Slot
        requires { 8 * self.old.stack < MAX_OFFSET }
        ensures stack {
            (stack_place result ≤ self.old.stack) × (self.new.stack ≤ self.old.stack + 1)
        }
        ensures slot {
            slot_from result ≡ Convention.next_slot (passing_from passing) (taken_from self.old)
        }
        ensures taken {
            taken_from self.new ≡ Convention.take_next (passing_from passing) (taken_from self.old)
        }
    {
        if let Passing::Float = passing {
            if self.floats < 8 {
                self.floats += 1;
                return Slot::Float(self.floats - 1);
            }
        }
        self.next_word()
    }

    pub fn next_word(&mut self) -> Slot
        requires { 8 * self.old.stack < MAX_OFFSET }
        ensures stack {
            (stack_place result ≤ self.old.stack) × (self.new.stack ≤ self.old.stack + 1)
        }
        ensures slot { slot_from result ≡ Convention.next_word (taken_from self.old) }
        ensures taken {
            taken_from self.new ≡ Convention.take_next Convention.in_word (taken_from self.old)
        }
    {
        if self.words < 6 {
            self.words += 1;
            return Slot::Word(self.words - 1);
        }

        self.stack += 1;
        Slot::Stack(self.stack - 1)
    }
}

impl Slot {
    /// The register in which the word is computed.
    pub fn carrier(self) -> Register
        ensures { result ≡ spec.carrier (slot_from self) }
    {
        match self {
            Slot::Word(index) => word_register(index),
            Slot::Float(_) | Slot::Stack(_) => Rax,
        }
    }
}

pub fn word_register(index: u32) -> Register
    ensures { result ≡ Convention.word_register index }
{
    match index {
        0 => Rdi,
        1 => Rsi,
        2 => Rdx,
        3 => Rcx,
        4 => R8,
        _ => R9,
    }
}

pub fn result_register(index: u32) -> Register
    ensures { result ≡ Convention.result_register index }
{
    match index {
        0 => Rax,
        1 => Rdx,
        2 => Rcx,
        3 => Rsi,
        4 => Rdi,
        5 => R8,
        _ => R9,
    }
}

pub fn float_register(index: u32) -> Xmm
    ensures { result ≡ Convention.float_register index }
{
    match index {
        0 => Xmm0,
        1 => Xmm1,
        2 => Xmm2,
        3 => Xmm3,
        4 => Xmm4,
        5 => Xmm5,
        6 => Xmm6,
        _ => Xmm7,
    }
}

/// Where a stack slot is, if the first is `start` bytes above `base`.
pub fn stack_slot(base: Register, start: u8, index: u32) -> Address
    requires { start + 8 * index ≤ MAX_OFFSET }
    ensures { result ≡ above base (start + 8 * index) }
{
    at(base, (start as u32 + 8 * index) as i32)
}

/// Where the caller puts it.
pub fn outgoing_slot(index: u32) -> Address
    requires { 8 * index < MAX_OFFSET }
    ensures { result ≡ above Register.Rsp (8 * index) }
{
    stack_slot(Rsp, 0, index)
}
