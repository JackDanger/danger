-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Machine.Closed

/-! States that differ only in what is left of the instructions under way. -/

@[expose] public section
namespace X86.User
variable {I : Interface} {κ ω : Type}

inductive Thread.EqUpToRest : Thread I κ → Thread I κ → Prop
  | same (t : Thread I κ) : EqUpToRest t t
  | running (r : Regs) (d : Bool) (t u : Prog Regs) : EqUpToRest (.running r d t) (.running r d u)

def UserMachine.EqUpToRest (t s : UserMachine I κ) : Prop :=
  t = { s with threads := t.threads } ∧ t.threads.length = s.threads.length ∧
    ∀ i, (t.threads.get i).EqUpToRest (s.threads.get i)

def Closed.EqUpToRest (t s : Closed I κ ω) : Prop :=
  t = { s with machine := t.machine } ∧ t.machine.EqUpToRest s.machine

end X86.User
