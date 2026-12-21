-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Machine.Step
public import X86User.Machine.World

/-! A machine in a world. A step with an event is taken by both, any other step by one. -/

@[expose] public section
namespace X86.User

/-- A machine, the state of its world, and what passed between them. -/
structure Closed (I : Interface) (κ ω : Type) extends machine : UserMachine I κ where
  world : ω
  /-- The events so far, oldest first. -/
  trace : List (Event I)

/-- What the step counts as for fairness, and the task of the world that takes it, if any. -/
structure Closed.Label where
  activity : Activity
  task : Option Nat

variable {I : Interface} {κ ω : Type} (isa : Isa) (h : UserConfig) (K : Kernel I κ)
    (W : World I ω) (s : Closed I κ ω)

inductive Closed.Step : Closed.Label → Closed I κ ω → Prop
  | ofMachine {l : Activity} {p : UserMachine I κ}
      (step : User.Step isa h K s.machine (l, none) p) :
      Step ⟨l, none⟩ { s with machine := p }
  /-- Only until the last process ends. -/
  | ofWorld {task : Option Nat} {w : ω} (running : s.status = none)
      (step : W.Step s.world (task, none) w) : Step ⟨.background, task⟩ { s with world := w }
  /-- The machine shows no event after the last process ends. -/
  | sync {l : Activity} {task : Option Nat} {e : Event I} {p : UserMachine I κ} {w : ω}
      (machine : User.Step isa h K s.machine (l, some e) p)
      (world : W.Step s.world (task, some e) w) :
      Step ⟨l, task⟩ ⟨p, w, s.trace ++ [e]⟩

end X86.User
