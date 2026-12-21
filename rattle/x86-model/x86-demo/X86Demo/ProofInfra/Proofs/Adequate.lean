-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86Demo.ProofInfra.Proofs.Invariant

/-! A lone thread that follows a plan is safe. It ends if the plan does and it may not wait. -/

@[expose] public section
namespace X86.User
variable {I : Interface} {κ σ ω : Type} {s t : Closed I κ ω}

theorem overlap_nil (loc : Loc) : overlap loc [] = false := by simp [overlap]

theorem not_races {K : Kernel I κ} {s : UserMachine I κ} {j junk loan}
    (absent : s.threads.get j = .absent) (drained : s.mem.drained (.processor j) = true) :
    s.racesWith K j junk loan = false := by
  simp [UserMachine.racesWith, absent, Thread.accesses, Thread.updates, overlap_nil, Memory.avoids,
    Memory.pending, Memory.drained_iff.1 drained]

namespace Follower
variable {T : Follower I κ σ ω} {x : σ} {d : Bool} {seen : Contents}

theorem Owes.covered {v thread} (owes : T.Owes x d v thread) :
    thread.Modelled T.K (T.K.viewOf T.i v.kernel) T.i := by
  cases thread with
  | absent => trivial
  | ready => trivial
  | running _ _ rest =>
    rw [owes.1]
    cases rest with
    | ret => exact owes.2.1
    | exit x => cases x <;> first | exact owes.2 | trivial
    | ask => exact .inl owes.2.1
  | inKernel _ rest =>
    rw [owes.2.1.2]
    have intact := Kernel.all_intact_reach owes.2.1.1
    cases rest with
    | ret => exact intact
    | exit how =>
      cases how with
      | fail | unmodelled => exact owes.2.2
      | thread => exact intact
    | ask q =>
      cases q with
      | choose => exact ⟨T.follows.answers _, intact⟩
      | rmw | exec => exact owes.2.2.elim
      | pinRead | pin | pinLoose | load | store =>
        exact Bool.and_eq_true_iff.2 ⟨(Bool.and_true _).trans
          (Kernel.accessible_reach (Bool.and_eq_true_iff.1 owes.2.2.1).1), intact⟩
      | _ => exact intact

theorem Holds.covered (holds : T.Holds x d s seen) : s.Modelled T.K T.W where
  machine.threads j := by
    by_cases own : j = T.i
    · exact own ▸ holds.owes.covered
    · exact holds.others j own ▸ trivial
  machine.raceFree i j _ apart := by
    by_cases own : j = T.i
    · rw [holds.others i (own ▸ apart)]
      rfl
    · have drained := holds.mem.drained (.processor j) fun e => own (Agent.processor.inj e)
      simp [not_races (holds.others j own) drained]
  describes j _ _ _ _ _ e := by
    cases holds.only e nofun
    exact ((holds.owing e).2.2.2 _ holds.after).1.1
  describesChange _ _ _ e := nomatch (holds.undisturbed _).symm.trans e
  promises.replies j _ _ _ _ _ e _ := by
    cases holds.only e nofun
    rw [UserMachine.seenBy_eq (holds.owing e).2.1.2]
    exact ((holds.owing e).2.2.2 _ holds.after).2.1
  promises.samples j _ _ x _ e := by
    cases holds.only e nofun
    cases x <;> exact (holds.owing e).2.2.elim
  promises.acts _ _ owes :=
    ⟨none, (T.follows.quiet.able _ _ owes).imp fun _ moves => ⟨moves, rfl⟩⟩
  defined _ _ _ _ moves := absurd moves (T.follows.quiet.still _ _ _ _)
  worldRaceFree _ _ _ _ moves := absurd moves (T.follows.quiet.still _ _ _ _)

theorem preserved : Preserved T.isa T.h T.K T.W T.goal fun s => ∃ x d, T.Inv x d s where
  covered := fun ⟨_, _, _, holds⟩ => holds.covered
  allowed := fun ⟨_, _, _, holds⟩ => holds.allowed
  running := fun ⟨_, _, _, holds⟩ => holds.running
  step := by
    intro s l t ⟨x, _, _, holds⟩ step
    obtain (finished | ⟨y, d, -, inv⟩) | ⟨d, inv⟩ := holds.step step
    · exact .inl finished
    · exact .inr ⟨y, d, inv⟩
    · exact .inr ⟨x, d, inv⟩

theorem Holds.waits (holds : T.Holds x d s seen) (waits : s.blocked T.K T.W T.i = true) :
    T.goal.mayWait := by
  unfold Closed.blocked at waits
  split at waits
  next e => exact holds.owing e
  next e =>
    rw [UserMachine.seenBy_eq (holds.owing e).2.1.2] at waits
    exact (holds.owing e).2.2.1.resolve_right (by simpa using waits)
  next e =>
    exact ((holds.owing e).2.2.2 _ holds.after).1.2.resolve_right fun due => by simp [due] at waits
  next => cases waits

theorem Holds.retired {u} (holds : T.Holds x false s seen) (ready : s.threads.get T.i = .ready u) :
    T.Past x s := by
  obtain ⟨y, next, here⟩ | ⟨delayed, -⟩ := holds.owing ready
  · have owes : T.Owes y true _ (.ready u) := .inr ⟨rfl, here⟩
    exact .inr ⟨y, true, next, seen, { holds with owes := ready ▸ owes }⟩
  · cases delayed

variable (eager : ¬ T.goal.mayWait)
include eager

def progress (x : σ) : Progress T.isa T.h T.K T.W T.i where
  Inv := T.Inv x
  Past := T.Past x
  other := by
    intro d s l t ⟨_, holds⟩ step other
    exact .inr (holds.idle step other)
  work := fun ⟨_, holds⟩ => holds.work
  retire := fun ⟨_, holds⟩ => holds.retire
  delay := fun ⟨_, holds⟩ => holds.delay
  retired := fun ⟨_, holds⟩ => holds.retired
  eager := fun ⟨_, holds⟩ waits => eager (holds.waits waits)

theorem finishes {r : Run T.isa T.h T.K T.W s} (fair : r.Fair) (ends : T.p.Ends x) {t}
    (inv : T.Inv x d (r.state t)) : ∃ u, (r.state u).status.isSome = true := by
  induction ends generalizing d t with
  | step _ ih =>
    obtain ⟨u, finished | ⟨y, _, next, inv⟩⟩ := (progress eager _).passes fair inv
    · exact ⟨u, finished.ended⟩
    · exact ih y next inv

end Follower

theorem adequate : Adequate := by
  intro I κ σ ω isa h f K W goal p s i x u ⟨_, seen, _⟩ follows alone ready here allowed after
  cases alone.kernel
  cases alone.trace
  let T : Follower I κ σ ω := ⟨isa, h, f, K, W, goal, i, p, follows⟩
  have owes : T.Owes x true _ (.ready u) := .inr ⟨rfl, here⟩
  have inv : T.Inv x true s :=
    ⟨seen, alone.others, alone.running, alone.mem, allowed, after, ready ▸ owes⟩
  have partially := T.preserved.partially ⟨x, true, inv⟩
  refine ⟨T.preserved.always ⟨x, true, inv⟩, partially, fun eager ends => ⟨partially, ?_⟩⟩
  exact fun r fair => T.finishes eager fair ends (t := 0) (r.first.symm ▸ inv)

end X86.User
