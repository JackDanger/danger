-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Machine.KernelProg

/-! Single requests, for any kernel. -/

@[expose] public section
namespace X86.User
variable {I : Interface} {κ : Type}

def request (q : KernelReq I κ) : KernelProg I κ q.Ans := .ask q .ret

/-- The result is the old state. -/
def getModifyState (f : κ → κ) : KernelProg I κ κ := request (.getModify f)

def get : KernelProg I κ κ := getModifyState fun x => x

def store (a : U64) (bytes : List Byte) : KernelProg I κ Unit := request (.store a bytes)

/-- `x`, if `a` fits. -/
def admitIf {α : Type} (fits : α → Bool) (a : α) (x : κ) : Option κ :=
  if fits a then some x else none

end X86.User
