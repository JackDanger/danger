// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Makes a Linux program of code that computes a number. The program prints the number.

use crate::assembler::Instr::{Alu, Div, JumpIf, Mov, MovImm, Neg, Pop, Push, Syscall, Test};
use crate::assembler::Reg::{Rax, Rbx, Rcx, Rdi, Rdx, Rsi, Rsp};
use crate::assembler::{AluOp, Cond, JUMP_SIZE, Reg, assemble, encode};
use crate::elf::{STACK_TOP, elf};

ghost { from Rattle.core.specs.Numbers.Decimal use digit };
ghost {
  from Rattle.exprc.specs.Machine use
    Computes, Exits, State, Triple, U64, is_negative, low_bytes, rax, rbx, slot, slots, unsigned,
    value
};
ghost { from Rattle.exprc.specs.Numbers use decimal, line };
ghost { from Rattle.exprc.specs.Process use Prints, Wrote };

const WRITE: u64 = 1;
const EXIT_GROUP: u64 = 231;
const OUTPUT: u64 = 1;

pub fn link(body: &[u8]) -> Vec<u8>
    ensures { (value : U64) → Computes body.now value → Prints result (line value) }
{
    let mut code = assemble(&[MovImm(Rsp, STACK_TOP)]);
    code.extend_from_slice(body);
    code.extend_from_slice(&print());
    code.extend_from_slice(&exit(0));
    elf(&code)
}

// ---- Printing. A number has up to 20 characters. The sizes are loose bounds, for the jumps.

fn print() -> Vec<u8>
    ensures runs {
        Triple (λ before. (before.stack ≡ []) × (before.trace ≡ [])) result 21
          (λ before after. Wrote (line (rax before)) after.trace)
    }
{
    let mut code = push_char(b'\n');
    code.extend_from_slice(&push_number());
    code.extend_from_slice(&print_stack());
    code
}

fn push_char(c: u8) -> Vec<u8>
    ensures runs {
        Triple (λ _. ⊤) result 1 λ before after.
          (after.stack ≡ slot c ∷ before.stack)
          × (rax after ≡ rax before)
          × (after.trace ≡ before.trace)
    }
    ensures size { length result ≤ 11 }
{
    assemble(&[MovImm(Rdx, c as u64), Push(Rdx)])
}

fn push_number() -> Vec<u8>
    ensures runs {
        Triple (λ _. ⊤) result 20 λ before after.
          (after.stack ≡ slots (decimal (rax before)) ++ before.stack)
          × (after.trace ≡ before.trace)
    }
{
    let mut code = assemble(&[Mov(Rbx, Rax)]);
    code.extend_from_slice(&if_negative(Rbx, &assemble(&[Neg(Rax)])));
    code.extend_from_slice(&repeat_until_zero(Rax, push_digit()));
    code.extend_from_slice(&if_negative(Rbx, &push_char(b'-')));
    code
}

fn push_digit() -> Vec<u8>
    ensures runs {
        Triple (λ _. ⊤) result 1 λ before after.
          let n = unsigned (rax before) in
          (after.stack ≡ slot (digit (n % 10)) ∷ before.stack)
          × (rax after ≡ slot (n / 10))
          × (rbx after ≡ rbx before)
          × (after.trace ≡ before.trace)
    }
    ensures size { length result ≤ 39 }
{
    assemble(&[
        MovImm(Rdx, 0),
        MovImm(Rcx, 10),
        Div(Rcx),
        MovImm(Rcx, b'0' as u64),
        Alu(AluOp::Add, Rdx, Rcx),
        Push(Rdx),
    ])
}

fn print_stack() -> Vec<u8>
    ensures runs {
        Triple (λ before. (before.stack ≢ []) × (before.trace ≡ [])) result 0
          (λ before after. Wrote (low_bytes before.stack) after.trace)
    }
{
    repeat_until_zero(Rax, print_and_pop())
}

/// It exits with 1 if the write returns less than its count, which is still in `rdx`.
fn print_and_pop() -> Vec<u8>
    ensures runs {
        (done : List ℕ)
        → Triple (λ before. (before.stack ≢ []) × Wrote done before.trace) result 0
            (λ before after.
              Wrote (done ++ low_bytes (take 1 before.stack)) after.trace
              × (after.stack ≡ drop 1 before.stack)
              × (unsigned (rax after) ≡ 8 * length after.stack))
    }
    ensures size { length result ≤ 93 }
{
    let mut code = assemble(&[
        MovImm(Rax, WRITE),
        MovImm(Rdi, OUTPUT),
        Mov(Rsi, Rsp),
        MovImm(Rdx, 1),
        Syscall,
        Alu(AluOp::Sub, Rax, Rdx),
    ]);
    code.extend_from_slice(&if_negative(Rax, &exit(1)));
    code.extend_from_slice(&assemble(&[
        Pop(Rcx),
        MovImm(Rax, STACK_TOP),
        Alu(AluOp::Sub, Rax, Rsp),
    ]));
    code
}

fn exit(status: u64) -> Vec<u8>
    ensures runs { Exits result status }
    ensures size { length result ≤ 24 }
{
    assemble(&[MovImm(Rax, EXIT_GROUP), MovImm(Rdi, status), Syscall])
}

// ---- Jumps, whose offsets take one byte

fn if_negative<level l>(r: Reg, body: &[u8]) -> Vec<u8>
where
    l >= 1,
    logic l
    ghost pre: { State → Type 0 }
    ghost depth: { ℕ }
    ghost post: { (before after : State) → Type 0 }
    requires short { length body.now < 128 }
    requires taken {
        Triple (λ s. pre s × (is_negative (value s r) ≡ true))
          body.now depth post
    }
    requires skipped {
        (s : State) → pre s → is_negative (value s r) ≡ false → post s s
    }
    ensures runs { Triple pre result depth post }
    ensures size { length result ≤ length body.now + 6 }
{
    let mut code = assemble(&[Test(r), JumpIf(Cond::NonNegative, body.len() as i8)]);
    code.extend_from_slice(body);
    code
}

/// One turn needs `need` words of stack, and the whole loop needs `depth`.
fn repeat_until_zero<level l>(r: Reg, mut body: Vec<u8>) -> Vec<u8>
where
    l >= 1,
    logic l
    ghost invariant: { (start now : State) → Type 0 }
    ghost measure: { State → ℕ }
    ghost need: { ℕ }
    ghost depth: { ℕ }
    ghost post: { (start end : State) → Type 0 }
    requires short { length body + 6 < 128 }
    requires turn {
        (start : State)
        → Triple (invariant start) body need
            (λ before after.
              let left = unsigned (value after r) in
              (0 < left → invariant start after × (measure after < measure before))
              × (left ≡ 0 → post start after))
    }
    requires room {
        (start now : State)
        → invariant start now
        → length now.stack + need ≤ length start.stack + depth
    }
    ensures runs { Triple (λ s. invariant s s) result depth post }
{
    encode(&mut body, Test(r));
    let distance = body.len() as i8 + JUMP_SIZE;
    encode(&mut body, JumpIf(Cond::NotEqual, -distance));
    body
}
