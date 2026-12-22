-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86Run.Fast.Queue

/-! Memory in a byte array, which compiled code updates in place. -/
namespace X86.Fast

structure Block where
  /-- The address of the first byte. -/
  base : Nat
  bytes : ByteArray
  /-- One entry a page, from address 0. A multiple of 8 marks a hole in `bytes`. -/
  rights : ByteArray
  /-- The addresses `bytes` does not hold. -/
  other : Contents

namespace Block
variable (b : Block) (a : Nat)

@[inline] def covers : Bool :=
  b.base ≤ a && a - b.base < b.bytes.size && b.rights.get! (a / pageBytes) % 8 != 0

@[noinline] def byte (b : @& Block) (a : Nat) : UInt8 :=
  if b.covers a then b.bytes.get! (a - b.base) else .ofBitVec (b.other.get a)

@[noinline] def set (x : Byte) : Block :=
  if b.covers a then { b with bytes := b.bytes.set! (a - b.base) (.ofBitVec x) }
  else { b with other := b.other.set a x }

def word (a : Nat) : (size : Nat) → UInt64
  | 0 => 0
  | size + 1 => (b.byte a).toUInt64 + 256 * word (a + 1) size

def read (a size : Nat) : Nat :=
  if size ≤ 8 then (b.word a size).toNat else (b.word a 8).toNat + read (a + 8) (size - 8) <<< 64

def contents : Contents := .ofFn fun a => (b.byte a).toBitVec

theorem get_set {bytes : ByteArray} {i x} (h : i < bytes.size) (j) :
    (bytes.set! i x).get! j = if i = j then x else bytes.get! j := by
  obtain ⟨data⟩ := bytes
  simp only [ByteArray.set!, ByteArray.get!, ← ByteArray.size_data] at *
  grind

theorem contents_set (x) : (b.set a x).contents = b.contents.set a x := by
  refine Table.ext _ _ fun (j : Nat) => ?_
  have same : (b.set a x).covers j = b.covers j := by unfold set; split <;> simp [covers]
  simp only [contents, Table.get_ofFn, Table.get_set', byte, same]
  unfold set
  by_cases here : @Eq Nat j a
  · subst here
    cases inside : b.covers j
    · simp [Table.get_set']
    · simp [covers] at inside
      simp [get_set, inside]
  · cases inside : b.covers a
    · simp [Table.get_set', here]
    · cases there : b.covers j
      · simp [here]
      · simp [covers] at inside there
        simp [get_set, inside, here, show a - b.base ≠ j - b.base by omega]

def value (a size : Nat) : Nat :=
  ((List.range' a size).map b.contents.get).foldr (fun x v => x.toNat + 2 ^ 8 * v) 0

theorem word_eq {size} (h : size ≤ 8) : (b.word a size).toNat = b.value a size := by
  induction size generalizing a with
  | zero => rfl
  | succ size ih =>
    have lt := value_lt ((List.range' a (size + 1)).map b.contents.get)
    have : 2 ^ (8 * (size + 1)) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
    simp only [word, value, List.range'_succ, List.map_cons, List.foldr_cons] at *
    rw [UInt64.toNat_add, UInt64.toNat_mul, UInt8.toNat_toUInt64, ih _ (by omega)]
    simp only [List.length_cons, List.length_map, List.length_range'] at lt
    exact (Nat.add_mod_mod ..).trans (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le lt this))

theorem read_eq (size) : b.read a size = b.value a size := by
  fun_induction read b a size with
  | case1 a size h => exact word_eq b a h
  | case2 a size h ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_le h)
    rw [ih, word_eq _ _ (Nat.le_refl _)]
    simp only [value, Nat.add_sub_cancel, List.range'_succ, List.map_cons, List.foldr_cons,
      List.range'_zero, List.map_nil, List.foldr_nil, Nat.shiftLeft_eq, Nat.add_assoc,
      Nat.reduceAdd]
    omega

instance : Ram Block where
  contents := contents
  get b a := (b.byte a).toBitVec
  read := read
  write := List.foldl fun b x => b.set x.1 x.2
  get_eq _ _ := rfl
  read_eq b a size := by rw [read_eq]; rfl
  write_eq b bytes := (List.foldl_hom contents fun b x => (b.contents_set ..).symm).symm

end Block
end X86.Fast
