-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Execve.Stack

/-! Building the stack on which a program starts. -/

@[expose] public section
namespace X86.User.Linux.Stack

structure Args where
  path : List Byte
  (args env : List (List Byte))
  random : Bits 128
  /-- Without the three entries that point into the stack. -/
  auxv : Auxv

namespace Args
variable (q : Args) (top : Nat)

def strings : List (List Byte) := q.args ++ q.env ++ [q.path]

def layout : Layout :=
  let stringsAddr := top - 8 - (cStrings q.strings).length
  { random := q.random, randomAddr := stringsAddr / 16 * 16 - 23, stringsAddr }

def fullAuxv : Auxv :=
  let l := q.layout top
  let pathAddr := l.stringsAddr + (cStrings (q.args ++ q.env)).length
  (AT_PLATFORM, .ofNat 64 (l.randomAddr + 16)) :: (AT_RANDOM, .ofNat 64 l.randomAddr)
    :: (AT_EXECFN, .ofNat 64 pathAddr) :: q.auxv

def argBlock : List Byte := Stack.argBlock (q.layout top).stringsAddr q.args q.env (q.fullAuxv top)

def rsp : Nat := ((q.layout top).randomAddr - (q.argBlock top).length) / 16 * 16

/-- What to store below `top`, with addresses. -/
def pieces : List (Nat × List Byte) :=
  let l := q.layout top
  [(q.rsp top, q.argBlock top), (l.randomAddr, l.randomAndPlatform),
   (l.stringsAddr, cStrings q.strings)]

def valid : Bool :=
  q.strings.all (!·.contains 0#8)
    && q.auxv.all (![AT_NULL, AT_PLATFORM, AT_RANDOM, AT_EXECFN].contains ·.1)
    && 0 <ᵇ q.rsp top && top <ᵇ 2 ^ 64

end Args
end X86.User.Linux.Stack
