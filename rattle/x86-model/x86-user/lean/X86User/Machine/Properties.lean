-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Fair
public import X86User.Machine.Modelled

/-! Statements about processes in a world. Each is about the runs from a state `s`, which need not
be a start. -/

@[expose] public section
namespace X86.User
variable {I : Interface} {κ ω : Type} (isa : Isa) (h : UserConfig) (K : Kernel I κ)
    (W : World I ω) (s : Closed I κ ω)

/-- No step of thread `i` is promised. -/
def Closed.blocked (i : Nat) : Bool :=
  match s.threads.get i with
  | .absent => true
  | .inKernel _ (.ask (.block ready) _) => !ready (s.seenBy K i).kernel
  | .inKernel _ (.ask (.receive q _ ready) _) =>
    !ready (s.seenBy K i).kernel && !W.willReply s.world i q
  | _ => false

/-- Unless it is blocked again and again, a thread ends instructions, and enters the kernel for a
signal that stays pending. All but non-temporal stores reach memory, and until the run ends a task
of the world that stays owed takes steps. -/
structure Closed.Fair (state : Nat → Closed I κ ω) (label : Nat → Closed.Label) : Prop where
  runs : ∀ i, Often fun u => (label u).activity = .commit i ∨ (state u).blocked K W i
  drains : ∀ i, Often fun u =>
    (state (u + 1)).mem.ordered (.thread i) = ((state u).mem.ordered (.thread i)).drop 1
  moves : ∀ k, Often fun u =>
    (label u).task = some k ∨ W.willMove (state u).world k = false ∨ (state u).status.isSome
  delivers : ∀ i, Often fun u => (label u).activity = .signal i ∨
    K.signalPending ((state u).seenBy K i).kernel i = false ∨ (state u).blocked K W i

abbrev Reachable : Closed I κ ω → Prop := Lts.Reachable (Closed.Step isa h K W) s

/-- An infinite run from `s`. Any state may stutter, so every path goes on. -/
structure Run extends run : Lts.Run (Closed.Step isa h K W) where
  first : state 0 = s

variable {isa h K W s} in
abbrev Run.Fair (r : Run isa h K W s) : Prop := Closed.Fair K W r.state r.label

/-- No run leaves what the model covers. -/
def Defined : Prop := Lts.Always (Closed.Step isa h K W) s (Closed.Modelled K W)

/-- `Defined`, and every reachable state that has ended meets `post`. -/
def Partial (post : ω → List (Event I) → I.Status → Prop) : Prop :=
  Defined isa h K W s ∧
    ∀ t status, Reachable isa h K W s t → t.status = some status → post t.world t.trace status

/-- `Partial`, and every fair run ends. -/
def Total (post : ω → List (Event I) → I.Status → Prop) : Prop :=
  Partial isa h K W s post ∧ ∀ r : Run isa h K W s, r.Fair → ∃ t, (r.state t).status.isSome

/-- Runs under `isa` can follow those under `other`: the same labels through states related by
`R`, and fairly if the other run is fair. -/
structure Closed.Simulates (other : Isa) (R : Closed I κ ω → Closed I κ ω → Prop) : Prop where
  reachable : ∀ u, Reachable other h K W s u → ∃ t, Reachable isa h K W s t ∧ R t u
  runs : ∀ r : Run other h K W s, ∃ q : Run isa h K W s, q.label = r.label ∧
    (∀ t, R (q.state t) (r.state t)) ∧ (r.Fair → q.Fair)

end X86.User
