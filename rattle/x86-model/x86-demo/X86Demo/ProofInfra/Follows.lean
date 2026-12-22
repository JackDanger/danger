-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86Demo.ProofInfra.Wp

/-! From single instructions to whole runs, for a process with one thread. -/

@[expose] public section
namespace X86.User
variable {I : Interface} {κ σ ω : Type}

/-- An abstract program, with one step for each instruction. -/
structure Spec (I : Interface) (κ σ : Type) where
  /-- What holds between instructions. -/
  Inv : σ → UserRegs → View I κ → Prop
  Next : σ → σ → Prop

/-- The `Spec` has taken one step from `x` or, if `delayed`, perhaps none. -/
def Spec.After (p : Spec I κ σ) (x : σ) (delayed : Bool) (u : UserRegs) (v : View I κ) : Prop :=
  (∃ y, p.Next x y ∧ p.Inv y u v) ∨ (delayed ∧ p.Inv x u v)

/-- There is no infinite sequence of steps. -/
inductive Spec.Ends (p : Spec I κ σ) : σ → Prop
  | step {x : σ} (next : ∀ y, p.Next x y → p.Ends y) : p.Ends x

variable (isa : Isa) (h : UserConfig) (f : Footprint) (K : Kernel I κ) (W : World I ω)
  (goal : TraceSpec I) (i : Nat) (p : Spec I κ σ)

def Spec.Committed (x : σ) (v : View I κ) (saved r : Regs) : (user : Bool) → Prop
  | true => p.After x false r.user v
  | false =>
    KernelProgWp f K W goal i (p.After x false) (K.enter i (syscallContext saved r) .syscall) [] v

def Spec.Done (x : σ) (v : View I κ) (r : Regs) (y : InstrState) : Prop :=
  CommitsInModel y.saved r r.inUserMode ∧
    p.Committed f K W goal i x { v with mem := y.mem } y.saved r r.inUserMode

def Spec.Raised (x : σ) (v : View I κ) (e : Exception) (y : InstrState) : Prop :=
  KernelProgWp f K W goal i (p.After x y.delayed) (K.enter i y.saved.user (.fault e)) []
    { v with mem := y.mem }

structure Refines : Prop where
  valid : f.Valid
  quiet : W.Passive
  answers : ∀ x, ∃ a, I.allows x a
  instruction : ∀ x r v j, p.Inv x r.user v → ThreadMode h (K.hasTiles v.kernel i) r.system →
    NothingPending r.hidden →
    Wp h (K.space v.kernel) f (p.Done f K W goal i x v) (p.Raised f K W goal i x v)
      (isa (h.cfg.cpu j) r .instruction) ⟨r, v.mem, false⟩
  interrupt : ∀ x u v, p.Inv x u v →
    KernelProgWp f K W goal i (p.After x true) (K.enter i u .interrupt) [] v
  calm : ∀ x u v, p.Inv x u v → K.signalPending v.kernel i = false
  current : ∀ x u v, p.Inv x u v → v.Current K i

/-- Only agent `i` has buffered stores, and it sees `seen`. -/
structure Sees (m : Memory Nat) (i : Agent Nat) (seen : Contents) : Prop where
  drained : ∀ a, a ≠ i → m.drained a
  buffered : ∀ e, e ∈ m.buffer.get i → f.Writes e.bytes.loc
  same : f.Same seen (m.view i)
  copies : ∀ a x, x ∈ m.prefetched.get a → ∀ y, y ∈ x.bytes → f.code y.1 → y.2 = seen.get y.1

/-- Thread `i` is the only one, and `v` is its view. -/
structure Alone (s : Closed I κ ω) (i : Nat) (v : View I κ) : Prop where
  others : ∀ j, j ≠ i → s.threads.get j = .absent
  kernel : s.kernel = v.kernel
  trace : s.trace = v.trace
  running : s.status = none
  mem : Sees f s.mem (.processor i) v.mem

/-- A lone thread that follows a `Spec` meets the goal. -/
def Adequate : Prop :=
  ∀ (I : Interface) (κ σ ω : Type) (isa : Isa) (h : UserConfig) (f : Footprint)
    (K : Kernel I κ) (W : World I ω) (goal : TraceSpec I) (p : Spec I κ σ) (s : Closed I κ ω)
    (i : Nat) (x : σ) (u : UserRegs) (v : View I κ),
    Refines isa h f K W goal i p → Alone f s i v → s.threads.get i = .ready u → p.Inv x u v →
    goal.allowed v.trace → W.Reachable s.trace s.world →
    Always isa h K W s (fun _ => goal.allowed) ∧
      Partial isa h K W s (fun _ => goal.post) ∧
      (¬ goal.mayWait → p.Ends x → Total isa h K W s fun _ => goal.post)

end X86.User
