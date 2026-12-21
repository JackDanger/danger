-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86.Proofs.Bytes

/-! Memory contents behind an interface, and a store buffer whose entries know their range. -/
namespace X86.Fast

class Ram (σ : Type) where
  contents : σ → Contents
  get : σ → PAddr → Byte
  read : σ → PAddr → (size : Nat) → Nat
  write : σ → Bytes → σ
  get_eq : ∀ s a, get s a = (contents s).get a
  read_eq : ∀ s a size,
    Bits.ofNat (8 * size) (read s a size) = (contents s).read (8 * size) (List.range' a size)
  write_eq : ∀ s bytes, contents (write s bytes) = (contents s).write bytes

instance : Ram Contents where
  contents := id
  get := Table.get
  read t a size := (t.read (8 * size) (List.range' a size)).toNat
  write := Contents.write
  get_eq _ _ := rfl
  read_eq _ _ _ := by simp
  write_eq _ _ := rfl

structure Slot where
  entry : BufferEntry
  (low high : Nat)
  inside : ∀ a : Nat, a ∈ entry.bytes.loc → low ≤ a ∧ a ≤ high

def lowest (low : Nat) : Bytes → Nat
  | [] => low
  | x :: rest => lowest (min low x.1) rest

def highest (high : Nat) : Bytes → Nat
  | [] => high
  | x :: rest => highest (max high x.1) rest

theorem lowest_le (low bytes) : lowest low bytes ≤ low ∧ ∀ a ∈ bytes.loc, lowest low bytes ≤ a := by
  fun_induction lowest low bytes <;> simp_all [Bytes.loc, Nat.le_min]
  next h => exact h.2

theorem le_highest (high bytes) :
    high ≤ highest high bytes ∧ ∀ a ∈ bytes.loc, a ≤ highest high bytes := by
  fun_induction highest high bytes <;> simp_all [Bytes.loc, Nat.max_le]
  next h => exact h.2

def Slot.of (e : BufferEntry) : Slot :=
  ⟨e, lowest (e.bytes.headD (1, 0#8)).1 e.bytes, highest 0 e.bytes, fun a h =>
    ⟨(lowest_le ..).2 a h, (le_highest ..).2 a h⟩⟩

def entries (q : List Slot) : List BufferEntry := q.map (·.entry)

theorem entries_of (q : List BufferEntry) : entries (q.map .of) = q := by
  simp [entries, Function.comp_def, Slot.of]

@[inline] def Slot.matters (s : Slot) (first past : Nat) : Bool :=
  (first ≤ s.high && s.low < past) || s.entry matches .fence .mfence

/-- The entries that matter to a load. -/
def near (q : List Slot) (a size : Nat) : List Slot :=
  if q.any (·.matters a (a + size)) then q.filter (·.matters a (a + size)) else []

theorem near_eq (q a size) : near q a size = q.filter (·.matters a (a + size)) := by
  unfold near
  split
  · rfl
  next h => exact (List.filter_eq_nil_iff.2 (by simpa using h)).symm

def stores (q : List Slot) : List Bytes := q.map (·.entry.bytes)

variable {q : List Slot} {a size : Nat}

theorem written_near {x b} (h : x ∈ List.range' a size) :
    (stores (near q a size)).foldl (byteAfter x) b = (stores q).foldl (byteAfter x) b := by
  rw [List.mem_range'_1] at h
  rw [near_eq]
  induction q generalizing b with
  | nil => rfl
  | cons s q ih =>
    rw [List.filter_cons]
    split
    · exact ih
    next far =>
      have : x ∉ s.entry.bytes.loc := fun m => by
        have := s.inside x m
        simp [Slot.matters] at far
        omega
      exact ih.trans (by simp [stores, written_outside this])

theorem fenced_near :
    (entries (near q a size)).any (·.isFence .mfence) = (entries q).any (·.isFence .mfence) := by
  simp only [entries, near_eq, List.any_map, List.any_filter]
  congr 1
  funext s
  rcases h : s.entry with _ | _ | _ | _ <;> simp [h, Slot.matters, BufferEntry.isFence]

theorem forwards_near : forwardsWhole (stores (near q a size)) (List.range' a size) =
    forwardsWhole (stores q) (List.range' a size) := by
  simp only [forwardsWhole, stores, near_eq, ← List.map_reverse, ← List.filter_reverse,
    List.find?_map, List.find?_filter]
  congr 3
  funext s
  cases h : overlap (List.range' a size) s.entry.bytes.loc
  · simp [h]
  · have h' := h
    simp only [overlap, List.any_eq_true, List.mem_range'_1, List.contains_iff_mem] at h'
    obtain ⟨x, r, m⟩ := h'
    have := s.inside x m
    simp [h, Slot.matters]
    omega

def isRun (a : Nat) : Loc → Bool
  | [] => true
  | x :: rest => x == a && isRun (a + 1) rest

theorem isRun_eq {loc : Loc} (h : isRun a loc = true) : List.range' a loc.length = loc := by
  fun_induction isRun a loc <;> simp_all [List.range'_succ]

variable {σ : Type} [Ram σ]

/-- Memory seen through the entries `close`. -/
@[inline] def seen (ram : σ) (close : List Slot) (a size : Nat) : Bits (8 * size) :=
  if close.isEmpty then Bits.ofNat _ (Ram.read ram a size) else
    let pending := stores close
    Bits.ofBytes _ ((List.range' a size).map fun x => pending.foldl (byteAfter x) (Ram.get ram x))

variable {n : Nat} {m : Memory (Fin n)} {i : Agent (Fin n)} {ram : σ}

theorem seenBy_near (queue : m.buffer.get i = entries q) {x} (h : x ∈ List.range' a size) :
    (m.view i).get x = (stores (near q a size)).foldl (byteAfter x) (m.contents.get x) := by
  rw [written_near h]
  simp [Memory.view, Memory.pending, queue, entries, stores, Function.comp_def]

theorem seen_eq (queue : m.buffer.get i = entries q) (contents : m.contents = Ram.contents ram) :
    seen ram (near q a size) a size = (m.view i).read (8 * size) (List.range' a size) := by
  unfold seen
  split
  next e =>
    rw [Ram.read_eq]
    refine Contents.read_congr _ fun x h => ?_
    rw [seenBy_near queue h, List.isEmpty_iff.1 e, contents]
    rfl
  next =>
    refine congrArg (Bits.ofBytes _) (List.map_congr_left fun x h => ?_)
    rw [seenBy_near queue h, contents, Ram.get_eq]

def canLoad (p : Profile) (close : List Slot) (loc : Loc) : Bool :=
  close.isEmpty || (!(entries close).any (·.isFence .mfence) &&
    (forwardsWhole (stores close) loc || p.allows .partialForwarding))

theorem canLoad_near {p} (queue : m.buffer.get i = entries q)
    (h : canLoad p (near q a size) (List.range' a size) = true) :
    m.canLoad p i (List.range' a size) = true := by
  have pending : m.pending i = stores q := by
    simp [Memory.pending, queue, entries, stores, Function.comp_def]
  rw [Memory.canLoad, Memory.fenced, queue, pending, ← fenced_near (a := a) (size := size),
    ← forwards_near]
  rcases Bool.or_eq_true_iff.1 h with e | h
  · simp [List.isEmpty_iff.1 e, entries, stores, forwardsWhole]
  · rwa [Bool.or_comm]

end X86.Fast
