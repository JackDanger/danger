-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86Demo.ProofInfra.Proofs.Lent
public import X86Demo.ProofInfra.Bytes
public import X86User.Proofs.Reach

/-! Splitting, joining and overwriting bytes at linear addresses. -/

@[expose] public section
namespace X86.User
variable {space : AddressSpace} {f : Footprint} {m : Contents} {kind : AccessKind} {la : Nat}
  {b : Byte} {bytes more : List Byte}

/-! ## Parts -/

theorem PointsTo.nil : PointsTo space f m kind la [] := ⟨nofun⟩

theorem PointsTo.head (h : PointsTo space f m kind la (b :: bytes)) :
    ∃ a, space.lookup kind la = some a ∧ m.get a = b ∧ f.allows kind a :=
  h.byte 0 b rfl

theorem PointsTo.drop (h : PointsTo space f m kind la bytes) (n : Nat) :
    PointsTo space f m kind (la + n) (bytes.drop n) := by
  refine ⟨fun k b found => ?_⟩
  rw [List.getElem?_drop] at found
  rw [Nat.add_assoc]
  exact h.byte (n + k) b found

theorem PointsTo.tail (h : PointsTo space f m kind la (b :: bytes)) :
    PointsTo space f m kind (la + 1) bytes :=
  h.drop 1

theorem PointsTo.left (h : PointsTo space f m kind la (bytes ++ more)) :
    PointsTo space f m kind la bytes := by
  refine ⟨fun k b found => ?_⟩
  have ⟨within, _⟩ := List.getElem?_eq_some_iff.1 found
  exact h.byte k b ((List.getElem?_append_left within).trans found)

theorem PointsTo.take (h : PointsTo space f m kind la bytes) (n : Nat) :
    PointsTo space f m kind la (bytes.take n) := by
  rw [← List.take_append_drop n bytes] at h
  exact h.left

theorem PointsTo.cons {a : PAddr} (found : space.lookup kind la = some a) (value : m.get a = b)
    (allowed : f.allows kind a) (rest : PointsTo space f m kind (la + 1) bytes) :
    PointsTo space f m kind la (b :: bytes) := by
  refine ⟨fun k c at_k => ?_⟩
  cases k with
  | zero =>
    cases at_k
    exact ⟨a, found, value, allowed⟩
  | succ k =>
    rw [Nat.add_comm k, ← Nat.add_assoc]
    exact rest.byte k c at_k

theorem PointsTo.append (first : PointsTo space f m kind la bytes)
    (second : PointsTo space f m kind (la + bytes.length) more) :
    PointsTo space f m kind la (bytes ++ more) := by
  induction bytes generalizing la with
  | nil => exact second
  | cons b bytes ih =>
    have ⟨a, found, value, allowed⟩ := first.head
    rw [List.length_cons, Nat.add_comm _ 1, ← Nat.add_assoc] at second
    exact .cons found value allowed (ih first.tail second)

/-! ## Locations -/

theorem Buffer.loc_eq (x : Buffer) : x.loc space = space.loc x.kind x.start.toNat x.size :=
  List.filterMap_map

theorem AddressSpace.loc_succ {a : PAddr} (found : space.lookup kind la = some a) (size : Nat) :
    space.loc kind la (size + 1) = a :: space.loc kind (la + 1) size :=
  List.filterMap_cons_some found

theorem AddressSpace.mem_loc {a : PAddr} {size : Nat} (inside : a ∈ space.loc kind la size) :
    ∃ k, k < size ∧ space.lookup kind (la + k) = some a := by
  have ⟨x, inRange, found⟩ := List.mem_filterMap.1 inside
  have ⟨k, within, e⟩ := List.mem_range'.1 inRange
  rw [e, Nat.one_mul] at found
  exact ⟨k, within, found⟩

theorem PointsTo.at (h : PointsTo space f m kind la bytes) {k : Nat} (within : k < bytes.length) :
    ∃ a, space.lookup kind (la + k) = some a ∧ f.allows kind a :=
  have ⟨a, found, _, allowed⟩ := h.byte k _ (List.getElem?_eq_getElem within)
  ⟨a, found, allowed⟩

theorem PointsTo.granted {start : U64} (h : PointsTo space f m kind start.toNat bytes) :
    Buffer.accessible ⟨start, bytes.length, kind⟩ space = true := by
  rw [Buffer.accessible, Buffer.addresses, List.all_map, List.all_eq_true]
  intro x inRange
  have ⟨k, within, e⟩ := List.mem_range'.1 inRange
  have ⟨a, found, _⟩ := h.at within
  rw [e, Nat.one_mul]
  exact Option.isSome_of_eq_some found

theorem View.Grants.pin {I κ} {K : Kernel I κ} {v : View I κ} {x pins} (one : v.Grants K [x])
    (rest : v.Intact K pins) : v.Intact K (x.pin (K.space v.kernel) :: pins) :=
  Bool.and_eq_true_iff.2 ⟨Buffer.pin_intact.trans (Bool.and_eq_true_iff.1 one).1, rest⟩

theorem PointsTo.allows (h : PointsTo space f m kind la bytes) {a : PAddr}
    (inside : a ∈ space.loc kind la bytes.length) : f.allows kind a := by
  have ⟨k, within, found⟩ := AddressSpace.mem_loc inside
  have ⟨a', found', allowed⟩ := h.at within
  cases found.symm.trans found'
  exact allowed

theorem PointsTo.writes (h : PointsTo space f m .write la bytes) :
    f.Writes (space.loc .write la bytes.length) :=
  fun _ inside => (h.allows inside).2

theorem PointsTo.values (h : PointsTo space f m kind la bytes) :
    (space.loc kind la bytes.length).map m.get = bytes := by
  induction bytes generalizing la with
  | nil => rfl
  | cons b bytes ih =>
    have ⟨a, found, value, _⟩ := h.head
    rw [List.length_cons, AddressSpace.loc_succ found, List.map_cons, value, ih h.tail]

theorem PointsTo.seen {seen : Contents} (h : PointsTo space f m .read la bytes)
    (same : f.Same m seen) :
    (space.loc .read la bytes.length).map seen.get = bytes := by
  rw [List.map_congr_left fun a inside => same a (h.allows inside)]
  exact h.values

/-! ## Writes -/

theorem PointsTo.congr {m' : Contents} (h : PointsTo space f m kind la bytes)
    (same : ∀ k a, k < bytes.length → space.lookup kind (la + k) = some a → f.allows kind a →
      m'.get a = m.get a) :
    PointsTo space f m' kind la bytes := by
  refine ⟨fun k b at_k => ?_⟩
  have ⟨within, _⟩ := List.getElem?_eq_some_iff.1 at_k
  have ⟨a, found, value, allowed⟩ := h.byte k b at_k
  exact ⟨a, found, (same k a within found allowed).trans value, allowed⟩

theorem PointsTo.write_outside {new : Bytes} (h : PointsTo space f m kind la bytes)
    (outside : ∀ k a, k < bytes.length → space.lookup kind (la + k) = some a → f.allows kind a →
      a ∉ new.loc) :
    PointsTo space f (m.write new) kind la bytes :=
  h.congr fun k a within found allowed => by
    rw [Contents.get_write, written_outside (outside k a within found allowed)]

theorem PointsTo.store_outside {start : Nat} (h : PointsTo space f m kind la bytes)
    (apart : space.Apart) (outside : la + bytes.length ≤ start ∨ start + more.length ≤ la) :
    PointsTo space f (space.store m start more) kind la bytes :=
  h.write_outside fun k a within found _ inside => by
    have ⟨j, within', found'⟩ := AddressSpace.mem_loc (mem_of_zip inside)
    have := apart _ _ _ _ a found found'
    omega

theorem AddressSpace.address_unique {kind' : AccessKind} {a a' : PAddr}
    (found : space.lookup kind la = some a) (found' : space.lookup kind' la = some a') :
    a = a' := by
  have ⟨x, mapped, e⟩ := Option.map_eq_some_iff.1 found
  have ⟨x', mapped', e'⟩ := Option.map_eq_some_iff.1 found'
  cases (Option.eq_some_of_filter_eq_some mapped).symm.trans
    (Option.eq_some_of_filter_eq_some mapped')
  exact e.symm.trans e'

theorem AddressSpace.store_cons {a : PAddr} (found : space.lookup .write la = some a) :
    space.store m la (b :: bytes) = space.store (m.write [(a, b)]) (la + 1) bytes := by
  rw [store, List.length_cons, loc_succ found]
  rfl

theorem PointsTo.write_before {a : PAddr} (h : PointsTo space f m kind (la + 1) bytes)
    (apart : space.Apart) (found : space.lookup .write la = some a) :
    PointsTo space f (m.write [(a, b)]) kind (la + 1) bytes :=
  h.write_outside fun k a' _ found' _ inside => by
    cases List.mem_singleton.1 inside
    have := apart _ _ _ _ _ found found'
    omega

/-- A store replaces the first `bytes.length` of the old bytes. -/
theorem PointsTo.store {old : List Byte} (h : PointsTo space f m kind la old)
    (room : PointsTo space f m .write la old) (apart : space.Apart)
    (fits : bytes.length ≤ old.length) :
    PointsTo space f (space.store m la bytes) kind la (bytes ++ old.drop bytes.length) := by
  induction bytes generalizing m la old with
  | nil => exact h
  | cons b bytes ih =>
    cases old with
    | nil => cases fits
    | cons c old =>
      have ⟨a, found, _, allowed⟩ := h.head
      have ⟨a', found', _⟩ := room.head
      cases AddressSpace.address_unique found found'
      have stored : (m.write [(a, b)]).get a = b := (m.get_set' a a b).trans (if_pos rfl)
      have first := PointsTo.cons found stored allowed .nil
      have later := room.tail.write_before (b := b) apart found'
      have rest := ih (h.tail.write_before apart found') later (Nat.le_of_succ_le_succ fits)
      rw [AddressSpace.store_cons found']
      exact (first.store_outside apart (.inl (Nat.le_refl _))).append rest

end X86.User
