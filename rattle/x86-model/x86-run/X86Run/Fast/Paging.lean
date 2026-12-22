-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86Run.Fast.View

/-! Translation through a held page, a whole walk at once, and a whole instruction at once. -/
namespace X86.Fast
variable {n : Nat} {cfg : Config n} {σ : Type} [Ram σ] {s : X86Machine n} {i : Fin n}
variable {v : View cfg σ} {r : Regs} {la : Bits 64} {acc : Access} {w : Walk} {a : Nat}

def paged (r : Regs) : Bool := r.cr0.pg && (r.efer.lma && !r.virt.inGuest)

theorem paged_host (on : paged r = true) : r.virt.inGuest = false := by simp_all [paged]

def serves (r : Regs) (la : Bits 64) (acc : Access) (w : Walk) : Bool :=
  match w.result with
  | .page page =>
    w.dropped.isEmpty && (page.dirty || !acc.needsDirty) && w.covers r.paging la &&
      w.permits r.paging acc
  | _ => false

def address (isRam : PAddr → Bool) (la : Bits 64) (w : Walk) : Translation :=
  match w.result with
  | .page page => w.address page isRam la
  | _ => .unmodelled

/-- The newest held page that serves the access. -/
def held (t : Tlb) (r : Regs) (la : Bits 64) (acc : Access) : Option Walk :=
  let low := la.toNat % 2 ^ r.cr4.linearBits
  if paged r then t.find? fun w => w.tag == low >>> w.level.shift && serves r la acc w else none

structure Held (t : Tlb) (r : Regs) (la : Bits 64) (acc : Access) (w : Walk) : Prop where
  paged : paged r = true
  member : w ∈ t
  serves : serves r la acc w = true

theorem held_sound {t} (h : held t r la acc = some w) : Held t r la acc w := by
  unfold held at h
  split at h
  next on =>
    have := List.find?_some h
    exact ⟨on, List.mem_of_find?_eq_some h, (Bool.and_eq_true_iff.1 this).2⟩
  next => cases h

theorem mem_lookup {t : Tlb} (on : paged r = true) (h : w ∈ Walk.root r.paging :: t)
    (covers : w.covers r.paging la = true) : w ∈ t.lookup r.paging la := by
  rw [Tlb.lookup, if_pos (Bool.and_eq_true_iff.1 on).1]
  exact List.mem_filter.2 ⟨h, covers⟩

theorem Held.quiet (h : Held v.tlb v.regs la acc w) :
    Quiet s i v (.translate la acc) (address cfg.isRam la w) := fun _ _ => by
  have ok := h.serves
  unfold Fast.serves at ok
  unfold address
  split at ok
  next page found =>
    simp only [Bool.and_eq_true] at ok
    have hit : v.tlb.Translate cfg.profile (cfg.cpu i) cfg.isRam v.regs.paging la acc none _ _ :=
      .hit w page (mem_lookup h.paged (.tail _ h.member) ok.1.2) found
        (by simp [Walk.keeps, List.isEmpty_iff.1 ok.1.1.1]) ok.2
        (Bool.or_eq_true_iff.2 (.inl ok.1.1.2))
    exact .alone (.answer rfl (.translate (.host hit (paged_host h.paged)))) rfl
  next => cases ok

/-- Follow the tables down from `w`. -/
@[specialize] def descend (cpu : CpuModel) (v : View cfg σ) (la : Bits 64) : Nat → Walk → Walk
  | 0, w => w
  | fuel + 1, w =>
    match w.result with
    | .table table =>
      let a := w.entryAddress table la
      let next := w.next cpu v.regs.paging la (seen v.ram (near v.queue a 8) a 8)
      if !w.level.is32 && table.writeBack && cfg.isRam table.base && w.covers v.regs.paging la &&
          !next.failed then
        descend cpu v la fuel next
      else w
    | _ => w

theorem descend_next (on : paged v.regs = true) (fuel) {extra : Tlb}
    (h : w ∈ Walk.root v.regs.paging :: extra) :
    descend (cfg.cpu i) v la fuel w = w ∨ Next s i { v with tlb := extra ++ v.tlb }
      { v with tlb := descend (cfg.cpu i) v la fuel w :: v.tlb } := by
  induction fuel generalizing w extra with
  | zero => exact .inl rfl
  | succ fuel ih =>
    unfold descend
    split
    case h_2 => exact .inl rfl
    rename_i table found
    extract_lets a next
    split
    case isFalse => exact .inl rfl
    rename_i ok
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at ok
    have member : w ∈ Walk.root v.regs.paging :: (extra ++ v.tlb) := List.mem_append_left v.tlb h
    have read : Next s i { v with tlb := extra ++ v.tlb } { v with tlb := [next] ++ v.tlb } := by
      refine .trans ?_ (.evict (v := v) [next] extra v.tlb)
      refine .access (.walk <| .host (.extend w table la _ (mem_lookup on member ok.1.2) found ok.2)
        (paged_host on)) rfl (.walkRead _ ?_)
      rw [Walk.entry, PageLevel.entryBytes, ok.1.1.1.1]
      exact (Contents.holds_place (by simp)).2 (seen_eq View.queue_eq rfl)
    refine .inr (read.trans ?_)
    rcases ih (extra := [next]) (.tail _ (.head _)) with e | h
    · rw [e]; exact .refl
    · exact h

/-- Walk from the root, keeping only the page found and `keep` older walks. -/
@[specialize] def View.fill (v : View cfg σ) (cpu : CpuModel) (keep : Nat) (la : Bits 64)
    (acc : Access) : View cfg σ :=
  let w := descend cpu v la 5 (.root v.regs.paging)
  if paged v.regs && serves v.regs la acc w then { v with tlb := w :: v.tlb.take keep }
  else { v with blocked := true }

theorem Next.fill {keep} : Next s i v (v.fill (cfg.cpu i) keep la acc) := by
  unfold View.fill
  dsimp only
  split
  next ok =>
    have ⟨on, ok⟩ := Bool.and_eq_true_iff.1 ok
    rcases descend_next (s := s) (i := i) (la := la) on 5 (extra := []) (.head _) with e | h
    · rw [e] at ok; cases ok
    · have := Next.evict (s := s) (i := i) (v := v)
        (descend (cfg.cpu i) v la 5 (.root v.regs.paging) :: v.tlb.take keep) (v.tlb.drop keep) []
      simp only [List.append_nil, List.cons_append, List.take_append_drop] at this
      exact h.trans this
  next => exact .refl

theorem succ_toNat (room : la.toNat % 4096 + 2 ≤ 4096) : (la + 1#64).toNat = la.toNat + 1 := by
  have := la.isLt
  simp only [Bits.toNat, BitVec.toNat_add, BitVec.toNat_ofNat] at *
  omega

theorem canonical_succ (room : la.toNat % 4096 + 2 ≤ 4096)
    (h : Segmentation.canonical r la = true) : Segmentation.canonical r (la + 1#64) = true := by
  have := la.isLt
  have next := succ_toNat room
  generalize la + 1#64 = lb at *
  cases five : r.cr4.la57 <;>
    simp [Segmentation.canonical, Cr4.linearBits, five, BitVec.toNat_eq,
      Nat.shiftRight_eq_div_pow, Bits.toNat] at * <;> omega

theorem flatAt_succ (room : la.toNat % 4096 + 2 ≤ 4096) (h : flatAt r la = true) :
    flatAt r (la + 1#64) = true := by
  have half : Bits.msb (la + 1#64) = la.msb := by
    have := succ_toNat room
    simp only [Bits.msb, Bits.bit, ← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide, Bits.toNat,
      decide_eq_decide] at *
    omega
  have same : Segmentation.lassViolation r (codeAccess r) (la + 1#64) 1 =
      Segmentation.lassViolation r (codeAccess r) la 1 := by
    simp [Segmentation.lassViolation, Segmentation.lastByte, Segmentation.wrongHalf, half]
  simp only [flatAt, succ_toNat room, same, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at *
  exact ⟨⟨canonical_succ room h.1.1, h.1.2⟩, h.2.imp_right fun x => ⟨x.1, by omega⟩⟩

theorem field_eq (x : Bits 64) (lo len) : x.field lo len = x.toNat / 2 ^ lo % 2 ^ len := by
  simp [Bits.field, Bits.slice, Bits.zext, Nat.shiftRight_eq_div_pow]

theorem serves_succ (room : la.toNat % 4096 + 2 ≤ 4096) :
    serves r (la + 1#64) acc w = serves r la acc w := by
  unfold serves
  split
  next found =>
    have : (la.toNat + 1) / 2 ^ w.level.shift = la.toNat / 2 ^ w.level.shift := by
      cases w.level <;> simp only [PageLevel.shift] <;> omega
    simp only [Walk.covers, Walk.shift, found, Walk.tagOf, field_eq, succ_toNat room, this]
  next => rfl

theorem address_succ (room : la.toNat % 4096 + 2 ≤ 4096) (frame : a % 4096 + 2 ≤ 4096)
    (h : address cfg.isRam la w = .ok a) : address cfg.isRam (la + 1#64) w = .ok (a + 1) := by
  unfold address at *
  split at h
  next page _ =>
    have : (la.toNat + 1) % 2 ^ w.level.shift = la.toNat % 2 ^ w.level.shift + 1 := by
      cases w.level <;> simp only [PageLevel.shift] <;> omega
    have same : (a + 1) / pageBytes = a / pageBytes := by unfold pageBytes; omega
    simp only [Walk.address, Walk.target, field_eq, succ_toNat room, Nat.pow_zero, Nat.div_one,
      this, ← Nat.add_assoc, Config.isRam] at *
    split at h
    next ok => cases h; rw [same, if_pos ok]
    next => cases h
  next => cases h

@[specialize] def holds (ram : σ) (a : Nat) : List Byte → Bool
  | [] => true
  | b :: rest => Ram.get ram a == b && holds ram (a + 1) rest

/-- No buffered store lies in the range, a fetch keeps every copy, and none fails it. -/
@[inline] def View.settled (v : View cfg σ) (a size : Nat) : Bool :=
  (near v.queue a size).isEmpty &&
    v.copies.all fun x => (x.rewritten || x.missed) &&
      (x.addr < a || a + size ≤ x.addr || x.val == Ram.get v.ram x.addr || !x.missed)

theorem settled_at {size x} (h : v.settled a size = true) (inside : a ≤ x ∧ x < a + size) :
    ((v.memory s i).stale (.processor i) x).all (!·.missed) = true ∧
      ((v.memory s i).view (.processor i)).get x = Ram.get v.ram x := by
  have ⟨clear, fresh⟩ := Bool.and_eq_true_iff.1 h
  rw [Memory.stale, seenBy_near View.queue_eq (List.mem_range'_1.2 inside),
    List.isEmpty_iff.1 clear, Ram.get_eq]
  refine ⟨?_, rfl⟩
  simp only [View.memory, get_set_self, List.all_eq_true, List.mem_filter, Bool.and_eq_true,
    beq_iff_eq]
  rintro y ⟨m, rfl, stale⟩
  have := (Bool.and_eq_true_iff.1 (List.all_eq_true.1 fresh y m)).2
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, Ram.get_eq] at this
  exact this.resolve_left
    (·.elim (·.elim (Nat.not_lt.2 inside.1) (Nat.not_le.2 inside.2)) (bne_iff_ne.1 stale))

theorem settled_keeps {size} (h : v.settled a size = true) :
    v.copies.all (fun x => x.rewritten || x.missed) = true :=
  List.all_eq_true.2 fun x m =>
    (Bool.and_eq_true_iff.1 (List.all_eq_true.1 (Bool.and_eq_true_iff.1 h).2 x m)).1

theorem quiet_fetch {loc : Loc} (keeps : v.copies.all (fun x => x.rewritten || x.missed) = true)
    (h : ∀ x ∈ loc, ∃ a size, v.settled a size = true ∧ a ≤ x ∧ x < a + size) :
    Quiet s i v (.fetch loc) (some (loc.map (Ram.get v.ram))) := fun _ _ => by
  have each x m := (h x m).elim fun _ h => h.elim fun _ h => settled_at (s := s) (i := i) h.1 h.2
  have : (v.memory s i).fetched (.processor i) loc = some (loc.map (Ram.get v.ram)) := by
    rw [Memory.fetched, List.any_eq_not_all_not, List.all_flatMap,
      List.all_eq_true.2 fun x m => (each x m).1, List.map_congr_left fun x m => (each x m).2]
    rfl
  refine .access (.answer rfl .fetch) rfl (this ▸ Memory.Serve.fetch (m := v.memory s i) loc) ?_
  simp only [View.memory, Memory.afterFetch, Memory.setPrefetched, set_set, get_set_self,
    List.nil_append, List.filter_eq_self.2 (List.all_eq_true.1 keeps)]

/-- The byte is in RAM, inside the range. -/
def Stored (ram : σ) (first size : Nat) (y : PAddr × Byte) : Prop :=
  (first ≤ y.1 ∧ y.1 < first + size) ∧ Ram.get ram y.1 = y.2

theorem reads {size} (clear : v.settled a size = true) :
    Reads (Quiet s i v) (Stored v.ram a size) := by
  intro block held
  rw [← List.map_congr_left fun y m => (held y m).2, ← Function.comp_def, ← List.map_map]
  exact quiet_fetch (settled_keeps clear)
    (List.forall_mem_map.2 fun y m => ⟨_, _, clear, (held y m).1⟩)

/-- Code from `la` on is at `a`. -/
def Maps (s : X86Machine n) (i : Fin n) (v : View cfg σ) (la : Bits 64) (a : Nat) :
    Nat → Prop
  | 0 => True
  | size + 1 =>
    Quiet s i v (.translate la (codeAccess v.regs)) (.ok a) ∧ Maps s i v (la + 1#64) (a + 1) size

theorem Held.maps {size} (h : Held v.tlb v.regs la (codeAccess v.regs) w)
    (found : address cfg.isRam la w = .ok a)
    (room : la.toNat % 4096 + size ≤ 4096) (frame : a % 4096 + size ≤ 4096) :
    Maps s i v la a size := by
  induction size generalizing la a with
  | zero => trivial
  | succ size ih =>
    refine ⟨found ▸ h.quiet, ?_⟩
    cases size with
    | zero => trivial
    | succ =>
      have two : la.toNat % 4096 + 2 ≤ 4096 := by omega
      exact ih ⟨h.paged, h.member, serves_succ two ▸ h.serves⟩ (address_succ two (by omega) found)
        (by rw [succ_toNat two]; omega) (by omega)

theorem fetches {bytes : List Byte} {first size}
    (inside : first ≤ a ∧ a + bytes.length ≤ first + size) (h : Maps s i v la a bytes.length)
    (flat : flatAt v.regs la = true) (same : holds v.ram a bytes = true)
    (room : la.toNat % 4096 + bytes.length ≤ 4096) :
    Fetches (Quiet s i v) (Stored v.ram first size) v.regs la bytes := by
  induction bytes generalizing la a with
  | nil => trivial
  | cons b rest ih =>
    simp only [holds, Bool.and_eq_true, beq_iff_eq, List.length_cons] at *
    refine ⟨flat, ⟨a, h.1, ⟨inside.1, show a < _ by omega⟩, same.1⟩, ?_⟩
    cases rest with
    | nil => trivial
    | cons c rest =>
      rw [List.length_cons] at *
      have two : la.toNat % 4096 + 2 ≤ 4096 := by omega
      exact ih (by omega) h.2 (flatAt_succ two flat) same.2 (by rw [succ_toNat two]; omega)

end X86.Fast
