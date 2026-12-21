-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Host
public import X86User.Linux.Kernel
public import X86User.Machine.Properties

/-! What it means for a file to be correct under Linux. docs/CLAIM.md states the claim about real
systems. -/

@[expose] public section
namespace X86.User.Linux
variable {ω : Type}

/-- The file has just been loaded, in an initial state of the world. -/
structure Start (h : Host) (W : World interface ω) (f : File) (launch : Launch)
    (s : Closed interface State ω) : Prop where
  machine : Loaded s.machine h.boot f launch
  world : W.Initial s.kernel.pid s.world
  trace : s.trace = []

/-- The file can start, so it is `loadable`. However Linux loads it on `h`, it and its descendants
in `scope` stay `Defined` and run to an end that `post` allows. -/
def Correct (isa : Isa) (h : Host) (A : Allocator) (scope : Scope) (W : World interface ω)
    (f : File) (launch : Launch) (post : ω → List (Event interface) → ExitStatus → Prop) : Prop :=
  (∃ s, Start h W f launch s) ∧
    ∀ s, Start h W f launch s → Total isa h.config (kernel A scope) W s post

end X86.User.Linux
