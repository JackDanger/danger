-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Machine.Properties
public import X86Demo.ProofInfra.Proofs.Lent

/-! A thread that never waits gets past its instruction in a fair run. It ends two instructions,
and is ready in between. -/

@[expose] public section
namespace X86.User
variable {I : Interface} {κ ω : Type} {isa : Isa} {h : UserConfig} {K : Kernel I κ}
    {W : World I ω} {i : Nat}
  {start s t : Closed I κ ω} {p q : UserMachine I κ} {e : Option (Event I)}

def Activity.owner : Activity → Option Nat
  | .progress i | .commit i | .delay i => some i
  | _ => none

theorem Activity.of_owner {l : Activity} (own : l.owner = some i) :
    l = .progress i ∨ l = .commit i ∨ l = .delay i := by
  cases l <;> cases own <;> simp

theorem Activity.by_cases (l : Activity) (i) :
    l.owner ≠ some i ∨ l = .progress i ∨ l = .commit i ∨ l = .delay i :=
  (Decidable.em (l.owner = some i)).symm.imp_right of_owner

theorem Closed.Step.machine {l} (step : s.Step isa h K W l t) :
    ∃ e, User.Step isa h K s.machine (l.1, e) t.machine := by
  cases step with
  | ofMachine step | sync step => exact ⟨_, step⟩
  | ofWorld => exact ⟨_, .stutter⟩

theorem Step.present {l} (step : Step isa h K p (l, e) q) (own : l.owner = some i) :
    p.threads.get i ≠ .absent := by
  cases step with
  | user _ step => cases step <;> cases own <;> simp [*]
  | _ => cases own <;> simp [*]

theorem UserMachine.seenBy_eq (current : K.viewOf i p.kernel = p.kernel) : p.seenBy K i = p :=
  congrArg ({ p with kernel := · }) current

theorem Step.running (step : Step isa h K p (.commit i, e) q) :
    (p.threads.get i).isRunning = true ∧ (q.threads.get i).isRunning = false := by
  obtain ⟨now, step⟩ := step
  cases step <;> exact ⟨congrArg _ now, congrArg _ (p.get_set ..)⟩

theorem Step.inKernel {l pins rest} (step : Step isa h K p (l, e) q) (own : l.owner = some i)
    (inside : p.threads.get i = .inKernel pins rest) :
    l = .progress i ∧ (q.threads.get i).isRunning = false := by
  cases step with
  | user now step => cases step <;> cases own <;> cases inside.symm.trans now
  | kernel _ work =>
    cases own
    cases work <;> simp only [UserMachine.get_set, Threads.get_nil, Thread.isRunning, and_self]
  | _ => cases own

/-- If `P` persists unless `G`, it holds later unless `G`. -/
theorem persists {P : Nat → Prop} {G : Prop} (keeps : ∀ t, P t → G ∨ P (t + 1)) {t u}
    (now : P t) (later : t ≤ u) : G ∨ P u := by
  induction later with
  | refl => exact .inr now
  | step _ ih => exact ih.elim .inl (keeps _)

variable (isa h K W i) in
/-- `Inv` holds until `Past` does, and `Past` holds after the end of an instruction. -/
structure Progress where
  Inv : (delayed : Bool) → Closed I κ ω → Prop
  Past : Closed I κ ω → Prop
  other : ∀ {d s l t}, Inv d s → Closed.Step isa h K W s l t → l.1.owner ≠ some i →
    Past t ∨ Inv d t ∧ (t.threads.get i).isRunning = (s.threads.get i).isRunning
  work : ∀ {d s k t}, Inv d s → Closed.Step isa h K W s ⟨.progress i, k⟩ t → Past t ∨ Inv d t
  retire : ∀ {d s k t}, Inv d s → Closed.Step isa h K W s ⟨.commit i, k⟩ t → Inv false t
  delay : ∀ {d s k t}, Inv d s → Closed.Step isa h K W s ⟨.delay i, k⟩ t → Past t ∨ Inv true t
  retired : ∀ {s u}, Inv false s → s.threads.get i = .ready u → Past s
  eager : ∀ {d s}, Inv d s → ¬ s.blocked K W i = true

namespace Progress
variable {P : Progress isa h K W i} {r : Run isa h K W start} {d : Bool}

theorem step {l} (inv : P.Inv d s) (step : Closed.Step isa h K W s l t) :
    P.Past t ∨ ∃ d', P.Inv d' t := by
  obtain ⟨l, _⟩ := l
  obtain other | rfl | rfl | rfl := l.by_cases i
  · exact (P.other inv step other).imp_right fun kept => ⟨d, kept.1⟩
  · exact (P.work inv step).imp_right (.intro _)
  · exact .inr ⟨_, P.retire inv step⟩
  · exact (P.delay inv step).imp_right (.intro _)

theorem step_of {u l} (move : (r.label u).activity = l) :
    Closed.Step isa h K W (r.state u) ⟨l, (r.label u).task⟩ (r.state (u + 1)) :=
  move ▸ r.step u

/-- After the end of an instruction, the next one starts only once `Past` holds. -/
theorem rests {l} (inv : P.Inv false s) (idle : (s.threads.get i).isRunning = false)
    (step : Closed.Step isa h K W s l t) :
    P.Past s ∨ P.Past t ∨ P.Inv false t ∧ (t.threads.get i).isRunning = false := by
  cases now : s.threads.get i with
  | absent => exact absurd (by rw [Closed.blocked, now]) (P.eager inv)
  | ready => exact .inl (P.retired inv now)
  | running => cases now ▸ idle
  | inKernel =>
    by_cases own : l.1.owner = some i
    · obtain ⟨_, alone⟩ := step.machine
      obtain ⟨_, _⟩ := l
      obtain ⟨rfl, idle⟩ := alone.inKernel own now
      exact .inr ((P.work inv step).imp_right (⟨·, idle⟩))
    · exact .inr ((P.other inv step own).imp_right fun ⟨kept, same⟩ => ⟨kept, same ▸ idle⟩)

theorem passes (fair : r.Fair) {t} (inv : P.Inv d (r.state t)) : ∃ u, P.Past (r.state u) := by
  have ⟨u, later, turn⟩ := fair.runs i t
  obtain past | ⟨_, inv⟩ := persists (G := ∃ u, P.Past (r.state u))
    (P := fun u => ∃ d, P.Inv d (r.state u))
    (fun u ⟨_, inv⟩ => (step inv (r.step u)).imp_left (⟨_, ·⟩)) ⟨d, inv⟩ later
  · exact past
  have first := step_of (turn.resolve_right (P.eager inv))
  have ⟨v, later, turn⟩ := fair.runs i (u + 1)
  obtain past | ⟨inv, idle⟩ := persists (G := ∃ u, P.Past (r.state u))
    (P := fun u => P.Inv false (r.state u) ∧ ((r.state u).threads.get i).isRunning = false)
    (fun u x => (rests x.1 x.2 (r.step u)).elim (.inl ⟨_, ·⟩) (.imp_left (⟨_, ·⟩)))
    ⟨P.retire inv first, first.machine.elim fun _ x => x.running.2⟩ later
  · exact past
  have ⟨_, second⟩ := (step_of (turn.resolve_right (P.eager inv))).machine
  cases idle.symm.trans second.running.1

end Progress
end X86.User
