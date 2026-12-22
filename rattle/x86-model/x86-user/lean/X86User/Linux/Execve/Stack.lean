-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Abi.Elf
public import X86User.Linux.Interface
public import X86User.Machine.AddressSpace

/-! The stack on which Linux starts a program (x86-64 psABI, 3.4). -/

@[expose] public section
namespace X86.User.Linux

/-- The readable bytes of an address space. -/
abbrev ByteView := U64 → Option Byte

def ByteView.Contains (read : ByteView) (a : Nat) (bytes : List Byte) : Prop :=
  a + bytes.length ≤ 2 ^ 64 ∧ ∀ i, i < bytes.length → read (Bits.ofNat 64 (a + i)) = bytes[i]?

/-- `key` occurs once, with this value. -/
def Auxv.Maps (auxv : Auxv) (key : U64) (value : Nat) : Prop :=
  auxv.filter (·.1 == key) = [(key, Bits.ofNat 64 value)]

/-- What a process is told about its program and interpreter. -/
structure Auxv.Describes (auxv : Auxv) (program : Image) (interpreter : Option Image) : Prop where
  phdr : auxv.Maps AT_PHDR (program.base + program.elf.phdr)
  phent : auxv.Maps AT_PHENT Elf.phentsize
  phnum : auxv.Maps AT_PHNUM program.elf.phnum
  pagesz : auxv.Maps AT_PAGESZ pageBytes
  base : auxv.Maps AT_BASE ((interpreter.map (·.base)).getD 0)
  entry : auxv.Maps AT_ENTRY program.entry

/-- The end mark, and the keys for the file, the stack and the vDSO. -/
def loaderAuxKeys : List U64 :=
  [AT_NULL, AT_PHDR, AT_PHENT, AT_PHNUM, AT_PAGESZ, AT_BASE, AT_ENTRY, AT_PLATFORM, AT_RANDOM,
   AT_EXECFN, AT_SYSINFO_EHDR]

namespace Stack

/-- Strings one after the other, each ended by a zero. -/
def cStrings (strings : List (List Byte)) : List Byte := strings.flatMap (· ++ [0#8])

/-- The addresses of strings packed from `a`, then a null pointer. -/
def pointers (a : Nat) : List (List Byte) → List U64
  | [] => [0#64]
  | s :: rest => Bits.ofNat 64 a :: pointers (a + s.length + 1) rest

def auxWords (auxv : Auxv) : List U64 := auxv.flatMap (fun x => [x.1, x.2]) ++ [AT_NULL, 0#64]

/-- What the stack pointer points at, if `args` and then `env` are packed from `a`. -/
def argBlock (a : Nat) (args env : List (List Byte)) (auxv : Auxv) : List Byte :=
  let words := pointers a args ++ pointers (a + (cStrings args).length) env ++ auxWords auxv
  (Bits.ofNat 64 args.length :: words).flatMap Bits.toBytes

/-- "x86_64" -/
def platformName : List Byte := [0x78#8, 0x38#8, 0x36#8, 0x5F#8, 0x36#8, 0x34#8]

/-- What the kernel chooses. -/
structure Layout where
  random : Bits 128
  /-- The address of the random bytes, which the platform name follows. -/
  randomAddr : Nat
  /-- The address of the arguments, which the environment and the path follow. -/
  stringsAddr : Nat

def Layout.randomAndPlatform (l : Layout) : List Byte := l.random.toBytes ++ cStrings [platformName]

structure LaidOut (read : ByteView) (rsp : U64) (path : List Byte) (args env : List (List Byte))
    (auxv : Auxv) (l : Layout) : Prop where
  aligned : rsp.toNat % 16 = 0
  holdsArgBlock : read.Contains rsp.toNat (argBlock l.stringsAddr args env auxv)
  holdsExtras : read.Contains l.randomAddr l.randomAndPlatform
  holdsStrings : read.Contains l.stringsAddr (cStrings (args ++ env ++ [path]))
  argBlockFirst : rsp.toNat + (argBlock l.stringsAddr args env auxv).length ≤ l.randomAddr
  stringsLast : l.randomAddr + l.randomAndPlatform.length ≤ l.stringsAddr
  noZeroByte : ∀ s, s ∈ args ++ env ++ [path] → s.contains 0#8 = false
  noZeroKey : ∀ x, x ∈ auxv → x.1 ≠ AT_NULL
  platform : auxv.Maps AT_PLATFORM (l.randomAddr + 16)
  random : auxv.Maps AT_RANDOM l.randomAddr
  execfn : auxv.Maps AT_EXECFN (l.stringsAddr + (cStrings (args ++ env)).length)

def Initial (read : ByteView) (rsp : U64) (path : List Byte) (args env : List (List Byte))
    (auxv : Auxv) : Prop :=
  ∃ l, LaidOut read rsp path args env auxv l

end Stack
end X86.User.Linux
