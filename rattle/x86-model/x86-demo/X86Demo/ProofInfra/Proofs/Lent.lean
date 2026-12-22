-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86Demo.ProofInfra.Proofs.Queue

/-! More about bytes pinned to the kernel. -/

@[expose] public section
namespace X86.User
variable {I : Interface} {κ : Type} {K : Kernel I κ} {s : UserMachine I κ} {i : Nat} {a : PAddr}

theorem UserMachine.Unknown.lends {kind loc} (free : s.Unknown K a)
    (covers : (s.space K).Permits kind loc) (inside : a ∈ loc) : s.Pins a :=
  free.elim mem_lent.1 fun lacks => (covers a inside).elim fun la e => (lacks.1 kind la e).elim

theorem unpinned (none : ∀ j, (s.threads.get j).pinned = []) : ¬ s.Pins a :=
  fun ⟨j, _, held, _⟩ => nomatch none j ▸ held

theorem not_contests {j x} (absent : s.threads.get j = .absent)
    (drained : s.mem.drained (.processor j) = true) : s.contests K j a x = false := by
  simp [UserMachine.contests, absent, Thread.updates, Thread.pinnedForWrite, Thread.pinned,
    Memory.avoids, Memory.pending, Memory.drained_iff.1 drained]

theorem without_free {free loc : Loc} (none : ∀ j, (s.threads.get j).pinned = [])
    (any : ∀ a, a ∈ free → s.Unknown K a) (covers : (s.space K).Permits .read loc) (v : loc.Value) :
    dropLoc free (loc.place v) = loc.place v := by
  refine List.filter_eq_self.2 fun x e => Bool.not_eq_true' _ ▸ Bool.eq_false_iff.2 fun inside => ?_
  exact unpinned none ((any _ (List.contains_iff_mem.1 inside)).lends covers
    (loc.place_loc v ▸ List.mem_map_of_mem e))

theorem UserMachine.fills_same {loc : Loc} {whole parts : Bytes}
    (calm : (s.threads.get i).contested = []) (fills : s.copyingTo i loc whole parts = true) :
    (s.mem.view (.processor i)).write parts = (s.mem.view (.processor i)).write whole := by
  simp only [copyingTo, calm, List.contains_nil, Bool.false_and, Bool.or_false] at fills
  refine Table.ext _ _ fun a => ?_
  rw [Contents.get_write, Contents.get_write]
  by_cases inside : a ∈ whole.loc ++ parts.loc
  · exact eq_of_beq (Bool.and_eq_true_iff.1 (List.all_eq_true.1 fills a inside)).2
  · rw [written_outside (mt (List.mem_append_left _) inside),
      written_outside (mt (List.mem_append_right _) inside)]

end X86.User
