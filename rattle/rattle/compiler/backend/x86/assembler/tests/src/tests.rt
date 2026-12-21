// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

ghost { from Rattle.assembler.specs.Assembler use AddsAtMost, empty };
ghost { from Rattle.assembler.specs.Labels use IsComplete };

use assembler::Instruction::{
    Alu, ClearHighHalves, LeaWide, LoadWide, Locked, Mov, Ret, SpreadWide, StoreWide,
};
use assembler::Register::{R12, Rax, Rbp, Rcx, Rsp};
use assembler::Source::{Imm, Mem};
use assembler::{Address, AluOp, Assembler, Condition, LockedOp, RelativeOp, Width, Xmm};
use object::Field::Near;
use object::{Field, Relocation, Runtime, Symbol};

const OVERFLOW: Symbol = Symbol::Runtime(Runtime::Overflow);

fn count_down() -> Assembler
    ensures complete { IsComplete result }
    ensures short { AddsAtMost empty result 128 }
{
    let mut asm = Assembler::new();
    let start = asm.new_label();
    let to_start = start.label();

    asm.bind(start);
    asm.emit(Alu(AluOp::Sub, Rax, Imm(1)));
    asm.jump(RelativeOp::JumpIf(Condition::NotEqual), to_start);
    asm.refer(RelativeOp::Jump, OVERFLOW);
    asm
}

#[test]
fn picks_the_shortest_form() {
    let mut asm = Assembler::new();
    asm.emit(Mov(Rax, Imm(1)));
    asm.emit(Mov(
        Rax,
        Mem(Address {
            base: Rbp,
            offset: -8,
        }),
    ));
    asm.emit(Locked(
        LockedOp::Add,
        Width::Bits16,
        Address {
            base: R12,
            offset: 0,
        },
        Rcx,
    ));
    asm.emit(Ret);

    let expected: &[u8] = &[
        0xB8, 1, 0, 0, 0, // mov eax, 1
        0x48, 0x8B, 0x45, 0xF8, // mov rax, [rbp - 8]
        0xF0, 0x66, 0x41, 0x0F, 0xC1, 0x0C, 0x24, // lock xadd [r12], cx
        0xC3, // ret
    ];
    assert_eq!(asm.finish_short().bytes(), expected);
}

#[test]
fn moves_wide_pieces() {
    let mut asm = Assembler::new();
    asm.emit(LoadWide(Address {
        base: Rbp,
        offset: -32,
    }));
    asm.emit(StoreWide(Address {
        base: R12,
        offset: 0,
    }));
    asm.emit(SpreadWide(Xmm::Xmm1));
    asm.emit(ClearHighHalves);

    let expected: &[u8] = &[
        0xC5, 0x7C, 0x10, 0x7D, 0xE0, // vmovups ymm15, [rbp - 32]
        0xC4, 0x41, 0x7C, 0x11, 0x3C, 0x24, // vmovups [r12], ymm15
        0xC4, 0x62, 0x7D, 0x59, 0xF9, // vpbroadcastq ymm15, xmm1
        0xC5, 0xF8, 0x77, // vzeroupper
    ];
    assert_eq!(asm.finish_short().bytes(), expected);
}

#[test]
fn joining_moves_relocations_but_not_jumps() {
    let code = count_down().finish_before(&count_down()).unwrap();

    let each: &[u8] = &[
        0x48, 0x83, 0xE8, 1, // start: sub rax, 1
        0x0F, 0x85, 0xF6, 0xFF, 0xFF, 0xFF, // jne start
        0xE9, 0, 0, 0, 0, // jmp abort
    ];
    assert_eq!(code.bytes().get(..15), Some(each));
    assert_eq!(code.bytes().get(15..), Some(each));
    assert_eq!(
        code.relocations(),
        [
            Relocation::new(11, Near, OVERFLOW),
            Relocation::new(26, Near, OVERFLOW)
        ]
    );
}

#[test]
fn a_relocation_for_an_address_covers_its_instruction() {
    let mut asm = Assembler::new();
    asm.refer(RelativeOp::JumpIf(Condition::Less), OVERFLOW);
    asm.refer(RelativeOp::LoadAddress(R12), OVERFLOW);
    let code = asm.finish_short();

    let expected: &[u8] = &[
        0x0F, 0x8C, 0, 0, 0, 0, // jl abort
        0x4C, 0x8D, 0x25, 0, 0, 0, 0, // lea r12, [rip + distance]
    ];
    assert_eq!(code.bytes(), expected);
    assert_eq!(
        code.relocations(),
        [
            Relocation::new(2, Near, OVERFLOW),
            Relocation::new(6, Field::Address(12), OVERFLOW)
        ]
    );
}

#[test]
fn rsp_is_never_an_index() {
    let mut asm = Assembler::new();
    asm.emit(LeaWide(Rsp, 8));

    let expected: &[u8] = &[0x48, 0x8D, 0x64, 0x24, 8]; // lea rsp, [rsp + 8]
    assert_eq!(asm.finish_short().bytes(), expected);
}
