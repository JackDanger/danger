-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Bits

/-! Numbers in `seccomp` filters: opcodes of classic BPF, the architecture, and actions. -/

@[expose] public section
namespace X86.User.Linux

/-! Classes, in bits 0 to 2. Class 7 copies between the registers. -/

abbrev BPF_LD : Nat := 0
abbrev BPF_LDX : Nat := 1
abbrev BPF_ST : Nat := 2
abbrev BPF_STX : Nat := 3
abbrev BPF_ALU : Nat := 4
abbrev BPF_JMP : Nat := 5
abbrev BPF_RET : Nat := 6

/-! Bits 4 to 7 of a load. -/

abbrev BPF_IMM : Nat := 0x00
abbrev BPF_ABS : Nat := 0x20
abbrev BPF_MEM : Nat := 0x60
abbrev BPF_LEN : Nat := 0x80

/-! Of arithmetic. -/

abbrev BPF_ADD : Nat := 0x00
abbrev BPF_SUB : Nat := 0x10
abbrev BPF_MUL : Nat := 0x20
abbrev BPF_DIV : Nat := 0x30
abbrev BPF_OR : Nat := 0x40
abbrev BPF_AND : Nat := 0x50
abbrev BPF_LSH : Nat := 0x60
abbrev BPF_RSH : Nat := 0x70
abbrev BPF_NEG : Nat := 0x80
abbrev BPF_XOR : Nat := 0xA0

/-! Of a jump. -/

abbrev BPF_JA : Nat := 0x00
abbrev BPF_JEQ : Nat := 0x10
abbrev BPF_JGT : Nat := 0x20
abbrev BPF_JGE : Nat := 0x30
abbrev BPF_JSET : Nat := 0x40

/-! Of a copy. -/

abbrev BPF_TXA : Nat := 0x80

abbrev AUDIT_ARCH_X86_64 : Bits 32 := 0xC000003E#32

/-! The actions that the model knows, harshest first. -/

abbrev SECCOMP_RET_KILL_PROCESS : Nat := 0x80000000
abbrev SECCOMP_RET_KILL_THREAD : Nat := 0
abbrev SECCOMP_RET_TRAP : Nat := 0x30000
abbrev SECCOMP_RET_ERRNO : Nat := 0x50000
abbrev SECCOMP_RET_LOG : Nat := 0x7FFC0000
abbrev SECCOMP_RET_ALLOW : Nat := 0x7FFF0000

end X86.User.Linux
