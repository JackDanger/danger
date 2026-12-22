-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Proofs.Lent

/-! How a queue of stores changes what its agent sees. -/

@[expose] public section
namespace X86
variable {π : Type} [DecidableEq π] {p : Profile} {m m' : Memory π} {i : Agent π}

theorem seenBy_enqueue (e : BufferEntry) : (m.enqueue i e).view i = (m.view i).write e.bytes := by
  simp [Memory.seenBy_eq, Memory.pending, Memory.enqueue, Memory.setBuffer, Table.get_set']

omit [DecidableEq π] in
theorem seenBy_free {a} (free : ∀ e, e ∈ m.buffer.get i → a ∉ e.bytes.loc) :
    (m.view i).get a = m.contents.get a :=
  foldl_outside (List.forall_mem_map.2 free)

omit [DecidableEq π] in
theorem seenBy_overwrite {bytes : Bytes}
    (free : ∀ a, a ∈ bytes.loc → ∀ e, e ∈ m.buffer.get i → a ∉ e.bytes.loc) :
    (m.overwrite bytes).view i = (m.view i).write bytes := by
  refine Table.ext _ _ fun a => ?_
  rw [Contents.get_write]
  by_cases inside : a ∈ bytes.loc
  · rw [seenBy_free (m := m.overwrite bytes) (free a inside), seenBy_free (free a inside)]
    exact Contents.get_write ..
  · rw [written_outside inside, Memory.get_seenBy, Memory.get_seenBy, Memory.overwrite,
      Contents.get_write, written_outside inside]

theorem drained_setQueue {a q} (other : a ≠ i) : (m.setBuffer i q).drained a = m.drained a := by
  simp [Memory.drained, Memory.setBuffer, Table.get_set', other]

theorem busy_of_internal (step : m.Internal p i m') : m.drained i = false := by
  cases step <;> simp [Memory.drained, *]

theorem queue_setQueue {q} : (m.setBuffer i q).buffer.get i = q := by
  simp [Memory.setBuffer, Table.get_set']

end X86

namespace X86.User
variable {π : Type} [DecidableEq π] {f : Profile}

/-- Every byte of every copy has the property. -/
def AllCopies (P : PAddr × Byte → Prop) (t : Table (Agent π) (List Prefetched)) : Prop :=
  ∀ a x, x ∈ t.get a → ∀ y, y ∈ x.bytes → P y

section
variable {a : Agent π} {m m' : Memory π}

theorem note_bytes {x : Prefetched} {kind loc y} (inside : y ∈ (x.note kind loc).bytes) :
    y ∈ x.bytes := by
  rw [Prefetched.bytes, Prefetched.note, List.mem_cons] at inside
  refine List.mem_cons.2 (inside.imp_right fun below => ?_)
  split at below
  · cases below
  · exact below

variable {P : PAddr × Byte → Prop}

theorem AllCopies.set {t : Table (Agent π) (List Prefetched)} {l} (all : AllCopies P t)
    (new : ∀ x, x ∈ l → ∀ y, y ∈ x.bytes → P y) : AllCopies P (t.set a l) := by
  intro b
  rw [Table.get_set']
  split
  · exact new
  · exact all b

namespace AllCopies
variable (all : AllCopies P m.prefetched)
include all

omit [DecidableEq π] in
theorem missing (bytes) : AllCopies P (m.markMissed bytes) :=
  fun a => List.forall_mem_map.2 (all a)

omit [DecidableEq π] in
theorem land (noticed bytes) : AllCopies P (m.land noticed bytes).prefetched := by
  cases noticed
  · exact all.missing bytes
  · exact all

theorem note (kind loc) : AllCopies P (m.noteWrites a kind loc).prefetched :=
  all.set (List.forall_mem_map.2 fun x held y inside => all a x held y (note_bytes inside))

theorem add (b) (first : P (b, (m.codeView a).get b)) (current : ∀ x, P (x, (m.view a).get x)) :
    AllCopies P (m.addPrefetched a b).prefetched :=
  all.set (List.forall_mem_cons.2 ⟨List.forall_mem_cons.2
    ⟨first, List.forall_mem_map.2 fun _ _ => current _⟩, all a⟩)

theorem internal (step : m.Internal f a m') : AllCopies P m'.prefetched := by
  cases step <;> exact all.land _ _

end AllCopies
end
end X86.User
