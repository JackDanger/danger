-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86Run.Run.Engine.State

/-! Quick answers to the kernel's looks at memory, away from bytes that are pinned for writing. -/
namespace X86.User.Runner
open Linux
variable {κ : Type} (s : RunState κ) (i : Nat)

/-- The lowest and highest frame of each buffer that is pinned for writing. -/
def Split.spans : List (Nat × Nat) :=
  s.threads.pinning.flatMap fun t => (t.pinned.filter (·.buffer.kind == .write)).map fun p =>
    (p.loc.min?.getD 0 / pageBytes, p.loc.max?.getD 0 / pageBytes)

def outside (spans : List (Nat × Nat)) (frame : Nat) : Bool :=
  spans.all fun y => frame < y.1 || y.2 < frame

theorem unpinned {a : Nat} (free : outside s.spans (a / pageBytes)) :
    a ∉ s.dense.pinnedForWrite := fun pinned => by
  obtain ⟨j, listed, pinned⟩ := List.mem_flatMap.1 pinned
  obtain ⟨p, held, inside⟩ := List.mem_flatMap.1 pinned
  have := List.all_eq_true.1 free _ (List.mem_flatMap.2 ⟨j, listed, List.mem_map_of_mem held⟩)
  have := Nat.div_le_div_right (c := pageBytes) (List.min?_getD_le_of_mem (k := 0) inside)
  have := Nat.div_le_div_right (c := pageBytes) (List.le_max?_getD_of_mem (k := 0) inside)
  grind

def Split.nonzero (spans : Thunk (List (Nat × Nat))) (frame : Nat) : Bool :=
  if !outside spans.get frame || !(s.queue.get (.processor i)).isEmpty then
    s.dense.nonzero i frame
  else if s.ram.blank frame then false
  else Nat.any 4096 fun k _ => (s.ram.byte (frame * 4096 + k)).toBitVec != 0#8

theorem Split.nonzero_eq : s.nonzero i (.mk fun _ => s.spans) = s.machine.nonzero i := by
  funext frame
  refine .trans ?_ (by rw [UserMachine.nonzero, ← s.pinned_machine]; rfl : s.dense.nonzero .. = _)
  unfold Split.nonzero
  split
  · rfl
  next quick =>
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at quick
    have none : s.dense.pinnedForWrite.filter (· / pageBytes == frame) = [] :=
      List.filter_eq_nil_iff.2 fun a pinned e => unpinned s (eq_of_beq e ▸ quick.1) pinned
    have view (a) : (s.dense.memView i).get a = (s.ram.byte a).toBitVec := by
      simp [Memory.view, Memory.pending, dense, Split.with, mem, List.isEmpty_iff.1 quick.2,
        Ram.contents]
    have scan : s.dense.nonzero i frame ↔
        ∃ k < 4096, (s.ram.byte (frame * 4096 + k)).toBitVec ≠ 0#8 := by
      simp only [UserMachine.nonzero, none, view]
      simp [pageBytes, List.mem_range']
      exact ⟨fun ⟨⟨_, k, low, e, used⟩, _⟩ => ⟨k, low, e ▸ used⟩,
        fun ⟨k, low, used⟩ => ⟨⟨_, k, low, rfl, used⟩, _, ⟨k, low, rfl⟩, used⟩⟩
    refine Bool.eq_iff_iff.2 (Iff.trans ?_ scan.symm)
    split
    next blank =>
      refine iff_of_false nofun fun ⟨k, low, e⟩ => e (s.ram.blank_zero _ ?_)
      rwa [show (frame * 4096 + k) / 4096 = frame by omega]
    next => generalize 4096 = size; simp [Nat.any_eq_finRange_any, Fin.exists_iff]

def Split.peek (K : Kernel interface κ) (x : Buffer) : Option (List Byte) :=
  let y := s.dense.seenBy K i
  let spans := s.spans
  if x.accessible (y.reach K) && (y.loc K x).all (outside spans <| · / pageBytes) then
    some ((y.loc K x).map (y.memView i).get)
  else y.peek K i x

theorem Split.peek_eq (K x) : s.peek i K x = (s.machine.seenBy K i).peek K i x := by
  refine .trans ?_ (congrArg (fun l => ite (_ && !overlap _ l) _ _) s.pinned_machine.symm)
  unfold Split.peek
  extract_lets y
  split
  next quick =>
    obtain ⟨granted, free⟩ := Bool.and_eq_true_iff.1 quick
    have : overlap (y.loc K x) y.pinnedForWrite = false :=
      List.any_eq_false.2 fun a named pinned =>
        unpinned s (List.all_eq_true.1 free a named) (List.contains_iff_mem.1 pinned)
    exact (if_pos (Bool.and_eq_true_iff.2 ⟨granted, congrArg not this⟩)).symm
  · rfl

/-- The step of thread `i`, if it is a look. -/
@[noinline] def Split.look (K : Kernel interface κ) : Option (RunState κ) :=
  if s.mem.fenced (.processor i) then none else
  match s.threads.get i with
  | .inKernel pins (.ask (.scanNonzero f) k) =>
    let y := f (s.nonzero i (.mk fun _ => s.spans)) (s.seen K i)
    some { s.set i (.inKernel pins (k ())) with kernel := y }
  | .inKernel pins (.ask (.peek x) k) =>
    some { s.set i (.inKernel pins (k (s.peek i K x, s.seen K i))) with kernel := s.seen K i }
  | _ => none

theorem Steps.look {h : UserConfig} {K t} (e : s.look i K = some t) : Steps h K s t := by
  unfold Split.look at e
  rw [Split.nonzero_eq] at e
  simp only [Split.peek_eq] at e
  split at e <;> try contradiction
  have unfenced := Bool.eq_false_iff.2 ‹_›
  rw [← Split.get_machine] at e
  split at e <;> cases e <;> simp only [Steps, Split.machine, Split.set, Live.expand_set]
  · exact .head (Step.kernel (s := s.machine) ‹_› (.answer .scanNonzero) unfenced) .start
  · exact .head (Step.kernel (s := s.machine) ‹_› (.answer .peek) unfenced) .start

end X86.User.Runner
