-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86Demo.ProofInfra.Wp

/-! An invariant that holds until the process ends gives `Defined`, `Always` and `Partial`. -/

@[expose] public section
namespace X86.User
variable {I : Interface} {κ ω : Type} {isa : Isa} {h : UserConfig} {K : Kernel I κ}
  {W : World I ω} {goal : TraceSpec I} {s t : Closed I κ ω}

theorem World.Reachable.event {trace w w' k e} :
    W.Reachable trace w → W.Step w (k, some e) w' → W.Reachable (trace ++ [e]) w'
  | ⟨id, first, starts, path⟩, step => ⟨id, first, starts, path.event step⟩

theorem World.Reachable.silent {trace w w' k} :
    W.Reachable trace w → W.Step w (k, none) w' → W.Reachable trace w'
  | ⟨id, first, starts, path⟩, step => ⟨id, first, starts, path.silent step⟩

theorem World.Passive.unheard {p q : UserMachine I κ} {w w' k e} (quiet : W.Passive)
    (calm : ∀ i, p.disturbed i = none)
    (inside : User.Step isa h K p (.background, some e) q) : ¬ W.Step w (k, some e) w' := by
  cases inside with
  | user _ step => cases step
  | act => exact fun | .act moves => quiet.still _ _ _ _ moves
  | reread _ _ y => cases (calm _).symm.trans y

theorem withNotice_none {i trace} {x : Option I.Notice} (shown : none = x.map (Event.notice i)) :
    withNotice i trace x = trace := by
  cases x <;> cases shown
  rfl

theorem withNotice_some {i trace e} {x : Option I.Notice}
    (shown : some e = x.map (Event.notice i)) :
    withNotice i trace x = trace ++ [e] := by
  cases x <;> cases shown
  rfl

structure TraceSpec.Finished (goal : TraceSpec I) (s : Closed I κ ω) : Prop where
  threads : s.threads = []
  allowed : goal.allowed s.trace
  post : ∃ status, s.status = some status ∧ goal.post s.trace status

namespace TraceSpec.Finished
variable (finished : goal.Finished s)
include finished

theorem absent (j) : s.threads.get j = .absent := finished.threads ▸ rfl

theorem over : s.status ≠ none :=
  have ⟨_, ended, _⟩ := finished.post
  fun e => nomatch ended.symm.trans e

theorem calm (j) : s.disturbed j = none := by rw [UserMachine.disturbed, finished.absent]

theorem covered : s.Modelled K W where
  machine.threads j := finished.absent j ▸ trivial
  machine.raceFree i _ _ _ := finished.absent i ▸ rfl
  describes j _ _ _ _ _ e := nomatch (finished.absent j).symm.trans e
  describesChange j _ _ e := nomatch (finished.calm j).symm.trans e
  promises.replies j _ _ _ _ _ e := nomatch (finished.absent j).symm.trans e
  promises.samples j _ _ _ _ e := nomatch (finished.absent j).symm.trans e
  promises.acts _ e := absurd e finished.over
  defined _ _ _ e := absurd e finished.over
  worldRaceFree i _ _ _ _ _ := finished.absent i ▸ rfl

theorem step {l} (step : Closed.Step isa h K W s l t) : goal.Finished t := by
  cases step with
  | ofMachine step =>
    cases step with
    | user e step => cases step <;> cases (finished.absent _).symm.trans e
    | kernel e => cases (finished.absent _).symm.trans e
    | contest _ _ race => cases finished.absent _ ▸ race
    | _ => exact ⟨finished.threads, finished.allowed, finished.post⟩
  | ofWorld e => exact absurd e finished.over
  | sync step =>
    cases step with
    | user e step => cases step; cases (finished.absent _).symm.trans e
    | kernel e => cases (finished.absent _).symm.trans e
    | act _ e => exact absurd e finished.over
    | reread _ _ e => cases (finished.calm _).symm.trans e

theorem ended : s.status.isSome = true :=
  have ⟨_, ended, _⟩ := finished.post
  congrArg Option.isSome ended

end TraceSpec.Finished

variable (isa h K W goal) in
structure Preserved (J : Closed I κ ω → Prop) : Prop where
  step : ∀ {s l t}, J s → Closed.Step isa h K W s l t → goal.Finished t ∨ J t
  covered : ∀ {s}, J s → s.Modelled K W
  allowed : ∀ {s}, J s → goal.allowed s.trace
  running : ∀ {s}, J s → s.status = none

namespace Preserved
variable {J : Closed I κ ω → Prop} (kept : Preserved isa h K W goal J) (start : J s)
include kept start

theorem reaches (reaches : Reachable isa h K W s t) : goal.Finished t ∨ J t := by
  induction reaches with
  | start => exact .inr start
  | step _ step ih => exact ih.elim (fun x => .inl (x.step step)) (kept.step · step)

theorem safe : Defined isa h K W s :=
  fun _ path => (kept.reaches start path).elim (·.covered) kept.covered

theorem always : Always isa h K W s fun _ => goal.allowed :=
  ⟨kept.safe start, fun _ path =>
    (kept.reaches start path).elim (·.allowed) kept.allowed⟩

theorem partially : Partial isa h K W s fun _ => goal.post := by
  refine ⟨kept.safe start, fun t status path ended => ?_⟩
  obtain ⟨-, -, _, same, post⟩ | holds := kept.reaches start path
  · cases ended.symm.trans same
    exact post
  · cases ended.symm.trans (kept.running holds)

end Preserved
end X86.User
