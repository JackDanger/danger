-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86Demo.ProofInfra.Proofs.Cycle

/-! Address computations in ordinary user mode: their checks pass in the lower half. -/

@[expose] public section
namespace X86.User
open Sem
open Segmentation (longModeBase canonical canonicalRange canonicalBase untag)
variable {size : Nat} {h : UserConfig} {r : Regs} {env : Env} {seg : Seg} {offset la : U64}
  {kind : AccessKind}

/-! ## From offsets to linear addresses -/

theorem canonical_high {a : U64} (high : 2 ^ 64 - 2 ^ 47 ≤ a.toNat) : canonical r a = true := by
  have low : (~~~a).toNat < 2 ^ 47 := by
    unfold Bits.toNat at *
    rw [BitVec.toNat_not]
    omega
  have flipped := canonical_low (r := r) low
  rwa [canonical, canonicalAt, BitVec.not_not, Bool.or_comm] at flipped

theorem toNat_add {k : Nat} (low : la.toNat + k < 2 ^ 47) :
    (la + Bits.ofNat 64 k).toNat = la.toNat + k := by
  unfold Bits.toNat at *
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem last_low (low : la.toNat + size ≤ 2 ^ 47) (some : 0 < size) :
    (la + Bits.ofNat 64 (size - 1)).toNat < 2 ^ 47 := by
  rw [toNat_add (by omega)]
  omega

theorem canonicalRange_low (low : la.toNat + size ≤ 2 ^ 47) (some : 0 < size) :
    canonicalRange r la size = true := by
  rw [canonicalRange, canonical_low (by omega), canonical_low (last_low low some)]
  rfl

theorem sext_low (low : la.toNat < 2 ^ 47) : Bits.sext 64 (la.slice 0 63) = la := by
  have sign : BitVec.msb (BitVec.setWidth 63 la) = false := by
    rw [BitVec.msb_setWidth]
    exact Nat.testBit_lt_two_pow (Nat.lt_trans low (by omega))
  rw [Bits.sext, Bits.slice, Bits.zext, BitVec.ushiftRight_zero,
    BitVec.signExtend_eq_setWidth_of_msb_false sign]
  refine BitVec.eq_of_toNat_eq ?_
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  unfold Bits.toNat at low
  omega

theorem clearTop_low (low : la.toNat < 2 ^ 47) : la.setBit 63 false = la := by
  have top : la >>> 63 = 0#64 :=
    BitVec.eq_of_toNat_eq (Nat.shiftRight_eq_zero _ _ (Nat.lt_trans low (by omega)))
  rw [Bits.setBit, Bits.splice, Bits.slice, top]
  exact BitVec.xor_zero

theorem Ordinary.untag (o : Ordinary h r) (low : la.toNat < 2 ^ 47) : untag r la = la := by
  have ⟨tags, upper⟩ := Bool.or_eq_false_iff.1 o.system.noPointerMasking
  have ⟨wide, narrow⟩ := Bool.or_eq_false_iff.1 tags
  have start : r.tagStart la = 63 := by
    rw [Regs.tagStart, msb_low low, wide, narrow]
    rfl
  rw [Segmentation.untag, upper, start, sext_low low, msb_low low, clearTop_low low]
  rfl

theorem Ordinary.checkedData (o : Ordinary h r) (low : la.toNat + size ≤ 2 ^ 47) (some : 0 < size) :
    Segmentation.checkedData r seg la size = .ret la := by
  have last := last_low low some
  have ordered : la.ule (la + Bits.ofNat 64 (size - 1)) = true := by
    rw [Bits.ule, leb_iff, toNat_add (by omega)]
    omega
  simp only [Segmentation.checkedData, Segmentation.checked, o.untag (la := la) (by omega),
    o.untag last, canonicalRange_low low some, canonical_low last, ordered]
  rfl

theorem Ordinary.start (o : Ordinary h r) :
    Segmentation.start r seg offset = longModeBase r seg + offset := by
  rw [Segmentation.start, o.width, wrap64, o.long]
  rfl

/-- The bytes at this offset in the segment are those at `la`. -/
structure Names (r : Regs) (seg : Seg) (offset : U64) (size : Nat) (la : U64) : Prop where
  linear : longModeBase r seg + offset = la
  offset : canonicalRange r offset size = true
  base : canonicalBase r (longModeBase r seg) = true

/-- Some bytes in the lower half. -/
structure Span (la : U64) (size : Nat) : Prop where
  low : la.toNat + size ≤ 2 ^ 47
  some : 0 < size

theorem canonicalBase_zero : canonicalBase r 0#64 = true := by
  unfold canonicalBase
  split
  · exact canonical_low (by decide)
  · rfl

theorem Names.flat (unbased : longModeBase r seg = 0#64) (span : Span la size) :
    Names r seg la size la :=
  ⟨unbased ▸ BitVec.zero_add la, canonicalRange_low span.low span.some,
    unbased ▸ canonicalBase_zero⟩

theorem Ordinary.segment (o : Ordinary h r) (names : Names r seg offset size la)
    (span : Span la size) :
    Segmentation.linear r seg offset size kind = .ret la := by
  have ⟨_, upper⟩ := Bool.or_eq_false_iff.1 o.system.noPointerMasking
  simp only [Segmentation.linear, o.mode, Segmentation.flat, o.start, names.linear, upper,
    o.checkedData span.low span.some, Segmentation.checked, canonicalRange_low span.low span.some]
  exact ite_self _

theorem Ordinary.linear (o : Ordinary h r) (names : Names r seg offset size la)
    (span : Span la size) : linearAddress seg offset size kind env r = .ret (la, r) := by
  have first := msb_low (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right span.some) span.low)
  have last := msb_low (last_low span.low span.some)
  refine bind_done rfl ?_
  simp only [o.segment names span, names.offset, names.base]
  refine bind_done rfl ?_
  iterate 2 refine bind_done (when_false (Bool.and_false _)) ?_
  refine bind_done (when_false (by rw [first, Bool.and_false])) ?_
  exact bind_done (when_done (o.checkSeparation seg kind first last)) rfl

theorem attempt_done {α : Type} {m : Sem α} {a} (done : m env r = .ret (a, r)) :
    attempt m env r = .ret (.inr a, r) := by
  refine bind_done rfl ?_
  rw [done]
  rfl

theorem Ordinary.checkAlignment (o : Ordinary h r) :
    Sem.checkAlignment la size env r = .ret ((), r) := by
  refine bind_done rfl (when_false ?_)
  rw [checksAlignment, o.user.noAlignment, Bool.and_false]
  rfl

theorem Ordinary.linearAligned (o : Ordinary h r) (names : Names r seg offset size la)
    (span : Span la size) : Sem.linearAligned seg offset size kind env r = .ret (la, r) :=
  bind_done (attempt_done (o.linear names span)) (bind_done o.checkAlignment rfl)

end X86.User
