-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86Run.Fast.Paging

/-! Translation in a guest, through a held walk of each table. -/
namespace X86.Fast
variable {n : Nat} {cfg : Config n} {σ : Type} [Ram σ] {s : X86Machine n} {i : Fin n}
variable {v : View cfg σ} {la : Bits 64} {acc : Access} {a : Nat}

abbrev Pair := Walk × Option NestedWalk

def nestedOwner (r : Paging) : Option NestedOwner :=
  r.space.bind fun s => s.nested.map fun
    | .ept root c => .ept root c
    | .npt _ c => .npt s.asid c s.host

theorem nestedOwner_eq (r) : nestedOwner r = (NestedWalk.root r).map (·.owner) := by
  unfold nestedOwner NestedWalk.root
  rcases r.space with _ | ⟨_, _ | _ | _, _⟩ <;> rfl

def final (cpu : CpuModel) (r : Paging) (la : Bits 64) (acc : Access) (w : Walk) : Option NestedAccess :=
  if r.cr0.pg then if w.covers r la then (w.nestedAccess cpu r la acc).filter (·.final) else none
  else some ⟨⟨la.toNat, acc, .page true true true, writeBackType⟩, true⟩

def second (isRam : PAddr → Bool) (r : Paging) (x : GuestAccess) : Option NestedWalk → Translation
  | none => GuestTlb.unnestedAddress isRam r x
  | some w =>
    match w.covers x.address && w.settled.isEmpty, w.serves x with
    | true, some page => w.address page isRam r x
    | _, _ => .unmodelled

def through (cpu : CpuModel) (isRam : PAddr → Bool) (r : Paging) (la : Bits 64) (acc : Access) (p : Pair) :
    Option PAddr :=
  (final cpu r la acc p.1).bind fun x =>
    match second isRam r x.target p.2 with
    | .ok a => some a
    | _ => none

def isPage (w : Walk) : Bool := w.result matches .page _

/-- The newest walks that serve the access. Without paging the first is not used. -/
def pair (cpu : CpuModel) (g : GuestTlb) (r : Paging) (la : Bits 64) (acc : Access) : Option Pair :=
  let (owner, low) := (r.owner, la.toNat % 2 ^ r.cr4.linearBits)
  if r.inGuest then
    (if r.cr0.pg then g.linear else [(owner, .root r)]).findSome? fun y =>
      if ((y.2.tag == low >>> y.2.level.shift && isPage y.2 && !y.2.unmarked r acc) || !r.cr0.pg) &&
          y.1 == owner then
        (final cpu r la acc y.2).bind fun x =>
          match nestedOwner r with
          | none => some (y.2, none)
          | some o =>
            (g.nested.find? fun w => w.tag == x.target.address >>> w.level.shift &&
              (w.serves x.target).isSome && w.settled.isEmpty && w.owner == o).map fun w => (y.2, some w)
      else none
  else none

structure Paired (g : GuestTlb) (r : Paging) (p : Pair) : Prop where
  inside : r.inGuest = true
  first : r.cr0.pg = true → (r.owner, p.1) ∈ g.linear
  owner : p.2.map (·.owner) = nestedOwner r
  second : ∀ w, p.2 = some w → w ∈ g.nested

theorem pair_sound {cpu g r p} (h : pair cpu g r la acc = some p) : Paired g r p := by
  simp only [pair, Option.ite_none_right_eq_some, Bool.and_eq_true] at h
  obtain ⟨y, member, found⟩ := List.exists_of_findSome?_eq_some h.2
  replace h := And.intro h.1 trivial
  simp only [Option.ite_none_right_eq_some, beq_iff_eq, Option.bind_eq_some_iff] at found
  obtain ⟨⟨-, own⟩, x, -, found⟩ := found
  replace member (on : r.cr0.pg = true) : (r.owner, y.2) ∈ g.linear := by
    rw [if_pos on] at member
    exact own ▸ member
  split at found
  next o => cases found; exact ⟨h.1, member, o.symm, fun _ e => nomatch e⟩
  next o =>
    obtain ⟨w, e, rfl⟩ := Option.map_eq_some_iff.1 found
    have := List.find?_some e
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact ⟨h.1, member, (congrArg some this.2).trans o.symm,
      fun _ same => Option.some.inj same ▸ List.mem_of_find?_eq_some e⟩

theorem Paired.quiet {p} (h : Paired v.guest v.regs.paging p)
    (found : through (cfg.cpu i) cfg.isRam v.regs.paging la acc p = some a) :
    Quiet s i v (.translate la acc) (.ok a) := fun _ _ => by
  obtain ⟨x, need, found⟩ := Option.bind_eq_some_iff.1 found
  split at found <;> cases found
  rename_i found
  have ⟨needed, last⟩ : x ∈ v.guest.nestedAccesses (cfg.cpu i) v.regs.paging (.linear la acc) ∧ x.final = true := by
    simp only [final, GuestTlb.nestedAccesses, Tlb.lookup] at need ⊢
    split at need
    next on =>
      simp only [Option.ite_none_right_eq_some, Option.filter_eq_some_iff] at need
      simp only [on, if_true]
      refine ⟨List.mem_append_left _ ?_, need.2.2⟩
      exact List.mem_filterMap.2 ⟨p.1, List.mem_filter.2 ⟨.tail _ (List.mem_append_right _
        (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨h.first on, beq_self_eq_true _⟩, rfl⟩)), need.1⟩,
        need.2.1⟩
    next off => cases need; simp [off]
  have answer : GuestTlb.Translate cfg.profile (cfg.cpu i) cfg.isRam v.regs.paging v.guest
      (.linear la acc) none (.ok a) v.guest := by
    refine .nested x needed ?_ (Bool.or_eq_true_iff.2 (.inl last))
    have owner := h.owner.trans (nestedOwner_eq _)
    obtain ⟨_, _ | w⟩ := p
    · exact found ▸ .unnested (Option.map_eq_none_iff.1 owner.symm)
    · obtain ⟨root, on, same⟩ := Option.map_eq_some_iff.1 owner.symm
      simp only [Fast.second] at found
      split at found
      next covers serves =>
        have ⟨covers, fresh⟩ := Bool.and_eq_true_iff.1 covers
        refine found ▸ .hit w _ (List.mem_filter.2 ⟨?_, covers⟩) serves
          (by simp [List.isEmpty_iff.1 fresh])
        simp [GuestTlb.current, on, same, h.second w rfl]
      next => cases found
  exact .alone (.answer rfl (.translate (.guest answer (Bool.or_eq_true_iff.2 (.inl h.inside))))) rfl

def spans (cpu : CpuModel) (isRam : PAddr → Bool) (r : Paging) (acc : Access) (p : Pair) (la : Bits 64)
    (a : Nat) : Nat → Bool
  | 0 => true
  | size + 1 => through cpu isRam r la acc p == some a && spans cpu isRam r acc p (la + 1#64) (a + 1) size

theorem Paired.maps {p size} (h : Paired v.guest v.regs.paging p)
    (found : spans (cfg.cpu i) cfg.isRam v.regs.paging (codeAccess v.regs) p la a size = true) :
    Maps s i v la a size := by
  induction size generalizing la a with
  | zero => trivial
  | succ _ ih =>
    have ⟨here, rest⟩ := Bool.and_eq_true_iff.1 found
    exact ⟨h.quiet (beq_iff_eq.1 here), ih rest⟩

end X86.Fast
