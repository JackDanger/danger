-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86User.Machine.Pins
import X86User.Proofs.Threads

/-! The list of threads, at a cost that does not grow with those that have ended. -/
namespace X86.User.Runner

/-- Threads, each with the number of absent ones before it. -/
abbrev Live (I : Interface) (κ : Type) : Type := List (Nat × Thread I κ)

namespace Live
variable {I : Interface} {κ : Type}

def expand : Live I κ → Threads I κ
  | [] => []
  | (gap, t) :: rest => .replicate gap .absent ++ t :: expand rest

def cons (gap : Nat) : Thread I κ → Live I κ → Live I κ
  | .absent, (more, t) :: rest => (gap + 1 + more, t) :: rest
  | t, rest => (gap, t) :: rest

def of (t : Threads I κ) : Live I κ := t.foldr (cons 0) []

def get : @& Live I κ → Nat → Thread I κ
  | [], _ => .absent
  | (gap, t) :: rest, i =>
    if i < gap then .absent else if i = gap then t else get rest (i - gap - 1)

def set : Live I κ → Nat → Thread I κ → Live I κ
  | [], i, t => [(i, t)]
  | (gap, u) :: rest, i, t =>
    if i < gap then cons i t ((gap - i - 1, u) :: rest)
    else if i = gap then cons gap t rest
    else cons gap u (set rest (i - gap - 1) t)

/-- The number of the next thread. -/
def next (l : Live I κ) : Nat := (l.map (·.1 + 1)).sum

/-- The number of the thread at position `k`, or `next`. -/
def number : @& Live I κ → (k : Nat) → Nat
  | [], _ => 0
  | (gap, _) :: _, 0 => gap
  | (gap, _) :: rest, k + 1 => gap + 1 + number rest k

def pinning (l : Live I κ) : Threads I κ :=
  l.filterMap fun (_, t) => if t.pinned.isEmpty then none else t

/-- The numbers of the threads that are present. -/
def numbers : Live I κ → (first : Nat := 0) → List Nat
  | [], _ => []
  | (gap, t) :: rest, first =>
    (if t.isAbsent then [] else [first + gap]) ++ numbers rest (first + gap + 1)

variable (l : Live I κ) (i : Nat) (t : Thread I κ)

theorem expand_cons : (cons i t l).expand = .replicate i .absent ++ t :: l.expand := by
  fun_cases cons i t l <;> simp [expand, ← List.replicate_append_replicate]

theorem expand_of (t : Threads I κ) : (of t).expand = t := by
  induction t <;> simp_all [of, expand, expand_cons]

theorem length_expand : l.expand.length = l.next := by
  induction l <;> simp_all [expand, next] <;> omega

theorem get_expand : l.expand.get i = l.get i := by
  rw [Threads.get_eq]
  fun_induction get l i <;> grind [expand]

theorem expand_set : (l.set i t).expand = l.expand.set i t := by
  refine Threads.ext ?_ fun j => ?_
  · rw [Threads.length_set]
    fun_induction set l i t <;> grind [expand, expand_cons]
  · rw [Threads.get_set', Threads.get_eq, Threads.get_eq]
    fun_induction set l i t generalizing j <;> grind [expand, expand_cons]

theorem pinned_expand :
    l.expand.flatMap Thread.pinnedForWrite = l.pinning.flatMap Thread.pinnedForWrite := by
  have : Thread.pinnedForWrite (.absent : Thread I κ) = [] := rfl
  induction l with
  | nil => rfl
  | cons x =>
    cases held : x.2.pinned <;>
      simp_all [expand, pinning, Thread.pinnedForWrite, List.flatMap_replicate]

end Live
end X86.User.Runner
