-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Machine.Properties

/-! What the program logic proves of a process, and what it needs of the world. -/

@[expose] public section
namespace X86.User
variable {I : Interface} {κ ω : Type} (isa : Isa) (h : UserConfig) (K : Kernel I κ)
    (W : World I ω) (s : Closed I κ ω)

/-- `Defined`, and every world and trace so far is allowed. -/
def Always (allowed : ω → List (Event I) → Prop) : Prop :=
  Defined isa h K W s ∧ Lts.Always (Closed.Step isa h K W) s fun t => allowed t.world t.trace

/-- It never acts on the process, and can take the steps it owes. -/
structure World.Passive (W : World I ω) : Prop where
  still : ∀ w task a w', ¬ W.Moves w task (some a) w'
  able : ∀ w task, W.willMove w task → ∃ w', W.Moves w task none w'

end X86.User
