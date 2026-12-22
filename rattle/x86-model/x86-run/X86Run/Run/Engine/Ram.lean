-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Std.Data.HashMap
import X86.Proofs.Bytes

/-! Memory as a map of pages, which compiled code updates in place. -/
namespace X86.User.Runner

structure Ram where
  /-- By frame. A page of the wrong size is not held yet. -/
  pages : Std.HashMap Nat ByteArray
  /-- The bytes that are not held: these below `limit`, and zeros above. -/
  initial : Contents
  limit : Nat

namespace Ram
variable (m : Ram) (a : Nat)

@[inline] def page (frame : Nat) : ByteArray := m.pages.getD frame .empty

@[noinline] def unheld (m : @& Ram) (a : Nat) : UInt8 :=
  if a < m.limit then .ofBitVec (m.initial.get a) else 0

@[inline] def byte : UInt8 :=
  let page := m.page (a / 4096)
  if page.size = 4096 then page.get! (a % 4096) else m.unheld a

/-- The frame holds zeros and was never written. -/
def blank (frame : Nat) : Bool := (m.page frame).size != 4096 && m.limit ≤ frame * 4096

def contents : Contents := .ofFn fun a => (m.byte a).toBitVec

def copy (m : @& Ram) (a size : Nat) : ByteArray := ⟨.ofFn (n := size) fun k => m.unheld (a + k)⟩

def zeros : ByteArray := ⟨.replicate 4096 0⟩

@[noinline] def fill (frame : Nat) : Ram :=
  let page := if frame * 4096 < m.limit then m.copy (frame * 4096) 4096 else zeros
  { m with pages := m.pages.insert frame page }

@[inline] def hold (frame : Nat) : Ram := if (m.page frame).size = 4096 then m else m.fill frame

/-- Apart from `set`, so that it works in place. -/
@[noinline] def setByte (x : UInt8) (pages : Std.HashMap Nat ByteArray) :
    Std.HashMap Nat ByteArray :=
  pages.modify (a / 4096) (·.set! (a % 4096) x)

def set (x : Byte) : Ram :=
  let m := m.hold (a / 4096)
  { m with pages := setByte a (.ofBitVec x) m.pages }

def write (bytes : Bytes) : Ram := bytes.foldl (fun m x => m.set x.1 x.2) m

def place (m : Ram) : Loc → List Byte → Ram
  | a :: loc, b :: bytes => place (m.set a b) loc bytes
  | _, _ => m

def bytes (m : @& Ram) (loc : Loc) : List Byte := loc.map fun a => (m.byte a).toBitVec

/-- The value of the first bytes, up to `count` of them. -/
def word (m : @& Ram) : (count : Nat) → Loc → UInt64
  | count + 1, a :: rest => (m.byte a).toUInt64 + 256 * word m count rest
  | _, _ => 0

def number (m : @& Ram) (loc : Loc) : Nat :=
  if loc.length ≤ 8 then (m.word 8 loc).toNat
  else (m.word 8 loc).toNat + number m (loc.drop 8) <<< 64
termination_by loc.length
decreasing_by simp; omega

@[inline] def read (loc : Loc) : loc.Value := Bits.ofNat _ (m.number loc)

theorem blank_zero (blank : m.blank (a / 4096)) : m.contents.get a = 0#8 := by
  simp only [Ram.blank, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at blank
  simp [contents, byte, unheld, blank.1, show ¬ a < m.limit by omega]

theorem size_copy (size) : (m.copy a size).size = size := Array.size_ofFn

theorem get_copy {size k} (h : k < size) : (m.copy a size).get! k = m.unheld (a + k) := by
  simp [copy, ByteArray.get!, h]

theorem copy_zeros {size} (above : m.limit ≤ a) : m.copy a size = ⟨.replicate size 0⟩ := by
  refine congrArg _ (Array.ext (by simp) fun k _ _ => ?_)
  simp [unheld, show ¬ a + k < m.limit by omega]

theorem page_fill (frame j) :
    (m.fill frame).page j = if j = frame then m.copy (frame * 4096) 4096 else m.page j := by
  have : (if frame * 4096 < m.limit then m.copy (frame * 4096) 4096 else zeros) =
      m.copy (frame * 4096) 4096 := ite_eq_left_iff.2 fun h => (m.copy_zeros _ (by omega)).symm
  simp only [page, fill, this]
  grind

theorem size_hold (frame) : ((m.hold frame).page frame).size = 4096 := by
  unfold hold
  split
  · assumption
  · simp [page_fill, size_copy]

theorem byte_hold (frame) : (m.hold frame).byte a = m.byte a := by
  unfold hold
  split
  · rfl
  next missing =>
    simp only [byte, page_fill]
    split
    next same =>
      rw [same, if_neg missing, if_pos (size_copy ..), get_copy _ _ (by omega)]
      exact congrArg _ (by omega)
    next => rfl

theorem contents_hold (frame) : (m.hold frame).contents = m.contents :=
  congrArg Table.ofFn (funext fun a => congrArg UInt8.toBitVec (m.byte_hold a frame))

theorem get_set {bytes : ByteArray} {i x} (h : i < bytes.size) (j) :
    (bytes.set! i x).get! j = if j = i then x else bytes.get! j := by
  obtain ⟨data⟩ := bytes
  simp only [ByteArray.set!, ByteArray.get!, ← ByteArray.size_data] at *
  grind

theorem contents_set (x) : (m.set a x).contents = m.contents.set a x := by
  refine Table.ext _ _ fun (j : Nat) => ?_
  rw [← m.contents_hold (a / 4096), Table.get_set']
  have size := m.size_hold (a / 4096)
  unfold set
  generalize m.hold (a / 4096) = m at *
  have page (y) : Ram.page { m with pages := setByte a y m.pages } (j / 4096) =
      if j / 4096 = a / 4096 then (m.page (a / 4096)).set! (a % 4096) y else m.page (j / 4096) := by
    simp only [Ram.page, setByte, Std.HashMap.getD_eq_getD_getElem?] at *
    generalize a / 4096 = b, j / 4096 = d at *
    cases e : m.pages[b]? <;> grind [ByteArray.size_empty]
  simp only [contents, Table.get_ofFn, byte, page]
  split
  next same =>
    have : (j % 4096 = a % 4096) = (j = a) := by grind
    simp [same, size, get_set, Nat.mod_lt, this]
    split <;> rfl
  next other => rw [if_neg fun (e : j = a) => other (e ▸ rfl)]; rfl

theorem contents_write (bytes) : (m.write bytes).contents = m.contents.write bytes :=
  (List.foldl_hom contents fun m _ => (m.contents_set ..).symm).symm

theorem place_eq (loc bytes) : m.place loc bytes = m.write (loc.zip bytes) := by
  induction loc generalizing m bytes with
  | nil => rfl
  | cons _ _ ih => cases bytes <;> first | rfl | exact ih ..

def value (bytes : List Byte) : Nat := bytes.foldr (fun x v => x.toNat + 2 ^ 8 * v) 0

theorem word_eq {count} (h : count ≤ 8) (loc) :
    (m.word count loc).toNat = value (m.bytes (loc.take count)) := by
  fun_induction word m count loc with
  | case1 count a rest ih =>
    have lt := value_lt (m.bytes ((a :: rest).take (count + 1)))
    have : 2 ^ (8 * (m.bytes ((a :: rest).take (count + 1))).length) ≤ 2 ^ 64 :=
      Nat.pow_le_pow_right (by decide) (by simp [bytes]; omega)
    rw [UInt64.toNat_add, UInt64.toNat_mul, UInt8.toNat_toUInt64, ih (by omega)]
    exact (Nat.add_mod_mod ..).trans (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le lt this))
  | case2 count loc other => cases count <;> cases loc <;> first | rfl | cases other _ _ _ rfl rfl

theorem value_append (low high) :
    value (low ++ high) = value low + value high * 2 ^ (8 * low.length) := by
  induction low with
  | nil => simp [value]
  | cons => simp only [value, List.cons_append, List.foldr_cons, List.length_cons] at *; grind

theorem number_eq (loc) : m.number loc = value (m.bytes loc) := by
  fun_induction number m loc with
  | case1 loc h => rw [word_eq _ (Nat.le_refl _), List.take_of_length_le h]
  | case2 loc h ih =>
    have := value_append (m.bytes (loc.take 8)) (m.bytes (loc.drop 8))
    rw [ih, word_eq _ (Nat.le_refl _), Nat.shiftLeft_eq]
    simp only [bytes, ← List.map_append, List.take_append_drop, List.length_map,
      List.length_take] at *
    rwa [show min 8 loc.length = 8 by omega, eq_comm] at this

theorem read_eq (loc : Loc) : m.read loc = m.contents.read _ loc := by
  rw [read, number_eq]; rfl

/-- Nothing is held at first. -/
def of (initial : Contents) (limit : Nat) : Ram := ⟨∅, initial, limit⟩

theorem contents_of {initial : Contents} {limit} (zeros : ∀ a, limit ≤ a → initial.get a = 0#8) :
    (of initial limit).contents = initial := by
  refine Table.ext _ _ fun (a : Nat) => ?_
  by_cases low : a < limit
  · simp [contents, byte, page, unheld, of, low]
  · simp [contents, byte, page, unheld, of, low, zeros a (Nat.le_of_not_lt low)]

attribute [irreducible] page

end Ram
end X86.User.Runner
