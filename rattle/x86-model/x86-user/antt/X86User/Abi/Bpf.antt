-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Numbers in `seccomp` filters: opcodes of classic BPF, the architecture, and actions.
use X86.Base.Bits.{Bits}
use X86.Init.{Nat, ◌#◌}

-- Classes, in bits 0 to 2. Class 7 copies between the registers.

abbrev pub BPF_LD : Nat
BPF_LD = 0

abbrev pub BPF_LDX : Nat
BPF_LDX = 1

abbrev pub BPF_ST : Nat
BPF_ST = 2

abbrev pub BPF_STX : Nat
BPF_STX = 3

abbrev pub BPF_ALU : Nat
BPF_ALU = 4

abbrev pub BPF_JMP : Nat
BPF_JMP = 5

abbrev pub BPF_RET : Nat
BPF_RET = 6

-- Bits 4 to 7 of a load.

abbrev pub BPF_IMM : Nat
BPF_IMM = 0x00

abbrev pub BPF_ABS : Nat
BPF_ABS = 0x20

abbrev pub BPF_MEM : Nat
BPF_MEM = 0x60

abbrev pub BPF_LEN : Nat
BPF_LEN = 0x80

-- Of arithmetic.

abbrev pub BPF_ADD : Nat
BPF_ADD = 0x00

abbrev pub BPF_SUB : Nat
BPF_SUB = 0x10

abbrev pub BPF_MUL : Nat
BPF_MUL = 0x20

abbrev pub BPF_DIV : Nat
BPF_DIV = 0x30

abbrev pub BPF_OR : Nat
BPF_OR = 0x40

abbrev pub BPF_AND : Nat
BPF_AND = 0x50

abbrev pub BPF_LSH : Nat
BPF_LSH = 0x60

abbrev pub BPF_RSH : Nat
BPF_RSH = 0x70

abbrev pub BPF_NEG : Nat
BPF_NEG = 0x80

abbrev pub BPF_XOR : Nat
BPF_XOR = 0xA0

-- Of a jump.

abbrev pub BPF_JA : Nat
BPF_JA = 0x00

abbrev pub BPF_JEQ : Nat
BPF_JEQ = 0x10

abbrev pub BPF_JGT : Nat
BPF_JGT = 0x20

abbrev pub BPF_JGE : Nat
BPF_JGE = 0x30

abbrev pub BPF_JSET : Nat
BPF_JSET = 0x40

-- Of a copy.

abbrev pub BPF_TXA : Nat
BPF_TXA = 0x80

abbrev pub AUDIT_ARCH_X86_64 : Bits 32
AUDIT_ARCH_X86_64 = 0xC000003E # 32

-- The actions that the model knows, harshest first.

abbrev pub SECCOMP_RET_KILL_PROCESS : Nat
SECCOMP_RET_KILL_PROCESS = 0x80000000

abbrev pub SECCOMP_RET_KILL_THREAD : Nat
SECCOMP_RET_KILL_THREAD = 0

abbrev pub SECCOMP_RET_TRAP : Nat
SECCOMP_RET_TRAP = 0x30000

abbrev pub SECCOMP_RET_ERRNO : Nat
SECCOMP_RET_ERRNO = 0x50000

abbrev pub SECCOMP_RET_LOG : Nat
SECCOMP_RET_LOG = 0x7FFC0000

abbrev pub SECCOMP_RET_ALLOW : Nat
SECCOMP_RET_ALLOW = 0x7FFF0000
