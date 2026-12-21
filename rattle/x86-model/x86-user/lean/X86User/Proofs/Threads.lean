-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Machine.UserMachine

/-! Facts about the list of threads. -/

@[expose] public section
namespace X86.User.Threads
variable {I : Interface} {κ : Type} (t : Threads I κ) (k j : Nat) (a b : Thread I κ)

theorem get_nil : get ([] : Threads I κ) k = .absent := rfl

theorem get_set' : (t.set k a).get j = if j = k then a else t.get j := by
  fun_induction set t k a generalizing j <;> cases j <;> simp [get, *]

theorem get_set : (t.set k a).get j = if j == k then a else t.get j := by simp [get_set']

theorem get_set_self : (t.set k a).get k = a := by simp [get_set']

theorem set_set : (t.set k a).set k b = t.set k b := by
  fun_induction set t k a <;> simp [set, *]

theorem length_set : (t.set k a).length = max t.length (k + 1) := by
  fun_induction set t k a <;> simp [*] <;> omega

theorem get_eq : t.get k = t[k]?.getD .absent := by
  fun_induction get t k <;> simp [*]

variable {t k}

theorem get_past (past : t.length ≤ k) : t.get k = .absent := by simp [get_eq, past]

theorem lt_length (present : t.get k ≠ .absent) : k < t.length :=
  Nat.lt_of_not_le fun past => present (get_past past)

theorem length_set_of (present : t.get k ≠ .absent) : (t.set k a).length = t.length := by
  have := lt_length present
  rw [length_set]; omega

theorem ext {u : Threads I κ} (length : t.length = u.length) (same : ∀ k, t.get k = u.get k) :
    t = u :=
  List.ext_getElem length fun k _ _ => by simpa [get_eq, *] using same k

theorem set_get (present : t.get k ≠ .absent) : t.set k (t.get k) = t :=
  ext (length_set_of _ present) fun j => by rw [get_set']; split <;> simp [*]

theorem get_map (f : Thread I κ → Thread I κ) (absent : f .absent = .absent) :
    get (t.map f) k = f (t.get k) := by
  fun_induction get t k <;> simp [get, *]

theorem mem_flatMap {α : Type} {f : Thread I κ → List α} (absent : f .absent = []) {x} :
    x ∈ t.flatMap f ↔ ∃ k, x ∈ f (t.get k) := by
  rw [List.mem_flatMap]
  refine ⟨fun ⟨_, e, inside⟩ => ?_, fun ⟨k, inside⟩ => ?_⟩
  · have ⟨k, _, found⟩ := List.getElem_of_mem e
    exact ⟨k, by simp [get_eq, *]⟩
  · have := lt_length (t := t) (k := k) fun e => by simp [e, absent] at inside
    exact ⟨t[k], List.getElem_mem _, by simpa [get_eq, *] using inside⟩

theorem flatMap_congr {α : Type} {f : Thread I κ → List α} {u : Threads I κ}
    (length : t.length = u.length) (same : ∀ k, f (t.get k) = f (u.get k)) :
    t.flatMap f = u.flatMap f := by
  induction t generalizing u <;> cases u <;> try cases length
  case nil => rfl
  case cons a _ ih b _ =>
    rw [List.flatMap_cons, List.flatMap_cons, show f a = f b from same 0,
      ih (Nat.succ.inj length) fun k => same (k + 1)]

theorem _root_.X86.User.UserMachine.CanStart.free {s : UserMachine I κ} {admit j x}
    (can : s.CanStart admit j x) : s.threads.get j = .absent :=
  get_past (Nat.le_of_eq can.next.symm)

end X86.User.Threads
