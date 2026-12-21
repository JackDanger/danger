-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.EqUpToRest
public import X86User.Exec.Interp
public import X86User.Correct

/-! The top-level statements. Proofs are in `Proofs`. -/

@[expose] public section
namespace X86.User.Theorems
open Linux

/-- Each level of evidence has an exact host, with AVX2, many processors and any valid settings,
such as the usual ones. -/
def ValidHostExists : Prop :=
  ∀ (last : Nat) (e : Evidence), last < 2 ^ 32 →
    (Settings.usual last).valid ∧ ∀ c : Settings, c.valid →
    ∃ h : Host, h.lastCore = last ∧ h.settings = c ∧ h.Valid e ∧ h.cfg.Exact e ∧
      (h.osxsave && h.xcr0.avx) ∧ h.Supports [.avx, .avx2, .fma, .f16c, .bmi1, .bmi2]

/-- Every state a `Defined` process reaches is on a fair run, so `Total` speaks of it. -/
def FairRunExists : Prop :=
  ∀ (I : Interface) (κ ω : Type) (isa : Isa) (h : UserConfig) (K : Kernel I κ)
    (W : World I ω) (s t : Closed I κ ω),
    Defined isa h K W s → Reachable isa h K W s t →
    ∃ r : Run isa h K W s, r.Fair ∧ ∃ k, r.state k = t

/-- Each choice of Linux has an allowed answer. -/
def AnswerExists : Prop := ∀ c, ∃ a, interface.allows c a

/-- The interpreter takes exactly the steps of the machine. The proof in antt, which is
constructive, needs decidable equality. -/
def UserInterpreterExact : Prop :=
  ∀ (I : Interface) [DecidableEq I.Request] [DecidableEq I.Choice] (κ : Type)
    (isa : Isa) (h : UserConfig) (K : Kernel I κ) (s t : UserMachine I κ) (l : StepLabel I),
    Step isa h K s l t ↔ ∃ a, a.Valid h K s ∧ Interp.next isa h K s a = some (l, t)

/-- With valid settings, a `loadable` file can start under any valid number for which the world
has an initial state. -/
def StartExists : Prop :=
  ∀ (ω : Type) (h : Host) (W : World interface ω) (f : File) (launch : Launch) (id : U64) (w : ω),
    h.settings.valid → loadable f launch → isTaskId id → W.Initial id w →
    ∃ s : Closed interface State ω, Start h W f launch s ∧ s.world = w

/-- A process `Defined` within a subset is so with more instructions, and has no new runs. -/
def SubsetSuffices : Prop :=
  ∀ (I : Interface) (κ ω : Type) (small large : InstrSet) (h : UserConfig)
    (K : Kernel I κ) (W : World I ω) (s : Closed I κ ω),
    (∀ regs bytes i, small regs bytes i → large regs bytes i) →
    Defined (isaWithin small) h K W s →
    Defined (isaWithin large) h K W s ∧
      Closed.Simulates (isaWithin small) h K W s (isaWithin large) Closed.EqUpToRest

end X86.User.Theorems
