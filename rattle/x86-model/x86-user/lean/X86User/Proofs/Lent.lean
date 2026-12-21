-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Bytes
public import X86User.Machine.Step
public import X86User.Proofs.Threads

/-! Threads, buffers, and bytes pinned to the kernel or outside the space. -/

@[expose] public section
namespace X86

theorem forwards_fewer {loc few : Loc} (within : ∀ a ∈ few, a ∈ loc) : (q : List Bytes) →
    (q.find? (overlap loc ·.loc)).all (fun x => loc.all (x.loc.contains ·)) = true →
    (q.find? (overlap few ·.loc)).all (fun x => few.all (x.loc.contains ·)) = true
  | [], _ => rfl
  | x :: q, whole => by
    rw [List.find?_cons] at whole ⊢
    cases e : overlap loc x.loc <;> rw [e] at whole
    · rw [overlap_eq_false.2 fun a m => overlap_eq_false.1 e a (within a m)]
      exact forwards_fewer within q whole
    · have covers a m := List.all_eq_true.1 whole a (within a m)
      cases few with
      | nil => cases q.find? _ <;> rfl
      | cons a =>
        rw [show overlap _ x.loc = true from List.any_eq_true.2 ⟨a, .head _, covers a (.head _)⟩]
        exact List.all_eq_true.2 covers

theorem Memory.Serve.fewer {π : Type} [DecidableEq π] {p} {m m' : Memory π} {i} {bytes few : Bytes}
    (served : m.Serve p i (.load bytes) m') (within : ∀ x ∈ few, x ∈ bytes) :
    m.Serve p i (.load few) m' := by
  cases served with
  | load _ ready current =>
    have ⟨unfenced, whole⟩ := Bool.and_eq_true_iff.1 ready
    refine .load _ (Bool.and_eq_true_iff.2 ⟨unfenced, Bool.or_eq_true_iff.2 ?_⟩)
      (List.all_eq_true.2 fun x e => List.all_eq_true.1 current x (within x e))
    exact (Bool.or_eq_true_iff.1 whole).imp_right (forwards_fewer
      (List.forall_mem_map.2 fun x e => List.mem_map_of_mem (within x e)) _)

end X86

namespace X86.User
variable {I : Interface} {κ : Type} {K : Kernel I κ} {s : UserMachine I κ} {i : Nat}
    {a : PAddr}

theorem UserMachine.get_set (s : UserMachine I κ) (i thread) :
    (s.setThread i thread).threads.get i = thread := by
  simp [UserMachine.setThread, Threads.get_set']

theorem Buffer.size_loc {x : Buffer} {space} (granted : x.accessible space = true) :
    (x.loc space).length = x.size :=
  (List.filterMap_length_eq_length.2 (List.all_eq_true.1 granted)).trans (by simp [addresses])

theorem Buffer.covers {x : Buffer} {space : AddressSpace} : space.Permits x.kind (x.loc space) :=
  fun _ inside =>
    have ⟨_, listed, e⟩ := List.mem_filterMap.1 inside
    have ⟨la, _, found⟩ := List.mem_map.1 listed
    ⟨la, found.trans e⟩

theorem Buffer.pin_intact {x : Buffer} {space} :
    (x.pin space).intact space = x.accessible space := by
  simp [pin, Pin.intact]

theorem Pin.covers {x : Pin} {space} (same : x.intact space = true) :
    space.Permits x.buffer.kind x.loc :=
  eq_of_beq (Bool.and_eq_true_iff.1 same).2 ▸ Buffer.covers

theorem mem_of_zip {loc : Loc} {bytes} (inside : a ∈ Bytes.loc (loc.zip bytes)) : a ∈ loc := by
  have ⟨x, inZip, e⟩ := List.mem_map.1 inside
  exact e ▸ (List.of_mem_zip (a := x.1) (b := x.2) inZip).1

def UserMachine.Pins (s : UserMachine I κ) (a : PAddr) : Prop :=
  ∃ i loan, loan ∈ (s.threads.get i).pinned ∧ loan.buffer.kind = .write ∧ a ∈ loan.loc

theorem UserMachine.mem_lent : a ∈ s.pinnedForWrite ↔ s.Pins a := by
  rw [pinnedForWrite, Threads.mem_flatMap rfl]
  simp [Thread.pinnedForWrite, Pins, and_assoc]

theorem UserMachine.yields_iff {x : Pin} :
    s.yields x = true ↔ x.isLooseInput = true ∨ x.loose = true ∧
    ∀ j, s.threads.get j ≠ .absent → ∀ y ∈ s.mem.prefetched.get (.processor j),
      overlap x.loc y.bytes.loc = false := by
  have absent {t : Thread I κ} : t.isAbsent = true ↔ t = .absent := by
    cases t <;> simp [Thread.isAbsent]
  simp only [yields, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, List.mem_range, absent,
    Bool.not_eq_true']
  exact or_congr_right (and_congr_right fun _ => forall_congr' fun j =>
    ⟨fun all here => (all (Threads.lt_length here)).resolve_left here,
      fun all _ => Classical.or_iff_not_imp_left.2 all⟩)

theorem mem_without {loc bytes x} : x ∈ dropLoc loc bytes ↔ x ∈ bytes ∧ x.1 ∉ loc := by
  simp [dropLoc]

theorem UserAnswer.exact {h : UserConfig} {r loc v m}
    (served : s.Serves h i (.load (loc.place v)) m) :
    UserAnswer h K s i r (.load loc) v r m :=
  .load [] nofun (served.fewer fun _ x => (mem_without.1 x).1)

theorem UserMachine.Serves.found {h : UserConfig} {who} {loc : Loc} {old new : loc.Value} {m}
    (served : s.Serves h i (.rmw who (loc.change old new)) m) :
    s.mem.contents.holds (loc.place old) = true := by
  cases served with
  | rmw _ _ _ current => exact Loc.oldBytes_change .. ▸ current

theorem UserAnswer.update {h : UserConfig} {r who loc f old m}
    (served : s.Serves h i (.rmw who (loc.change old (f old))) m) :
    UserAnswer h K s i r (.rmw who loc f) old r m :=
  .rmw old served (Contents.holds_iff.2 fun x e =>
    Contents.holds_iff.1 served.found x (mem_without.1 e).1)

/-- An update that meets no pinned byte gets what memory holds. -/
theorem UserMachine.Serves.exact {h : UserConfig} {who} {loc : Loc} {old new v : loc.Value}
    {m} (served : s.Serves h i (.rmw who (loc.change old new)) m)
    (known : s.mem.contents.holds (dropLoc s.pinnedForWrite (loc.place v)) = true)
    (free : ∀ a, a ∈ loc → ¬ s.Pins a) : v = old :=
  ((Contents.holds_place rfl).1 (Contents.holds_iff.2 fun x e => Contents.holds_iff.1 known x
    (mem_without.2 ⟨e, fun p => free _ (loc.place_loc v ▸ List.mem_map_of_mem e)
      (mem_lent.1 p)⟩))).trans ((Contents.holds_place rfl).1 served.found).symm

theorem UserMachine.fills_within {loc : Loc} {whole parts : Bytes}
    (fills : s.copyingTo i loc whole parts = true) (inside : a ∈ parts.loc) :
    (∃ loan, loan ∈ (s.threads.get i).pinned ∧ loan.buffer.kind = .write ∧ a ∈ loan.loc) ∧
      a ∈ loc := by
  have := List.all_eq_true.1 fills a (List.mem_append_right _ inside)
  simp only [Bool.and_eq_true, List.contains_iff_mem] at this
  exact ⟨by simpa [Thread.pinnedForWrite, and_assoc] using this.1.1, this.1.2⟩

theorem UserMachine.input_one {junk x loc} (free : ∀ y ∈ junk, ¬ (s.setThread i .absent).Pins y.1) :
    s.input i junk [⟨x, loc, true⟩] =
      if x.kind == .read then loc.map (s.memView i).get else [] := by
  have : junk.filter ((s.setThread i .absent).pinnedForWrite.contains ·.1) = [] :=
    List.filter_eq_nil_iff.2 fun y e p => free y e (mem_lent.1 (List.contains_iff_mem.1 p))
  rw [input, this]
  cases e : x.kind == .read <;> simp [Pin.isLooseInput, Contents.write, e]

theorem UserMachine.input_length {junk x loc} :
    (s.input i junk [⟨x, loc, true⟩]).length = if x.kind == .read then loc.length else 0 := by
  cases e : x.kind == .read <;> simp [input, Pin.isLooseInput, e]

theorem Thread.contest_nil (t : Thread I κ) : t.contest [] = t := by cases t <;> rfl

theorem Thread.contest_unpinned {t : Thread I κ} {loc} (none : t.pinned = []) :
    t.contest loc = t ∧ t.contested = [] := by
  rcases t with _ | _ | _ | ⟨⟨_, _, _⟩⟩ <;> cases none <;>
    simp [contest, contested, Pins.underLoose]

theorem Thread.contest_absent {t : Thread I κ} {loc} : t.contest loc = .absent ↔ t = .absent := by
  cases t <;> simp [contest]

theorem Threads.get_contest (t : Threads I κ) (loc j) :
    Threads.get (t.map (Thread.contest loc)) j = (t.get j).contest loc :=
  Threads.get_map _ rfl

theorem UserMachine.next_of_accepts {a} (ok : s.accepts K a) :
    ∃ x, x ∈ (K.effectOf s.kernel a).next :=
  List.exists_mem_of_ne_nil _ (by simpa using (Bool.and_eq_true_iff.1 ok).2)

theorem Step.threads {isa} {h : UserConfig} {e t} (step : Step isa h K s (.background, e) t)
    (j) : ∃ loc, t.threads.get j = (s.threads.get j).contest loc := by
  cases step with
  | user _ step => cases step
  | act => exact ⟨_, s.threads.get_contest ..⟩
  | @contest i =>
    by_cases own : j = i
    · subst own; exact ⟨_, s.get_set ..⟩
    · exact ⟨[], ((Threads.get_set' ..).trans (if_neg own)).trans (Thread.contest_nil _).symm⟩
  | _ => exact ⟨[], (Thread.contest_nil _).symm⟩

theorem Step.absent {isa} {h : UserConfig} {e t} (step : Step isa h K s (.background, e) t)
    {j} : t.threads.get j = .absent ↔ s.threads.get j = .absent :=
  (step.threads j).elim fun _ e => e ▸ Thread.contest_absent

theorem UserMachine.undisturbed (calm : (s.threads.get i).contested = []) :
    s.disturbed i = none := by
  rw [disturbed, calm]; split <;> rfl

end X86.User
