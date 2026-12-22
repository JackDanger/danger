-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module
public import X86.Arith.Scalar
open X86 Insn BitVec

/-- The condition of `jb` holds of the flags of `a - b` exactly when `a` is below `b`. -/
public theorem jb_after_cmp (a b : BitVec 64) (f : Flags) :
    Cond.below.holds (subFlags a b (a - b) f) = a.ult b := by
  have : a - b = a + ~~~b + (ofBool true).setWidth 64 := by
    rw [BitVec.sub_eq_add_neg, neg_eq_not_add, BitVec.add_assoc]; rfl
  rw [this, ult_eq_not_carry, carry_succ]
  change getLsbD _ 63 = _
  simp only [getLsbD_or, getLsbD_and, getLsbD_not, getLsbD_add_add_bool, Nat.reduceLT]
  generalize a.getLsbD 63 = x, b.getLsbD 63 = y, carry .. = c
  decide +revert

#check jb_after_cmp
#print axioms jb_after_cmp

/-- This one is false. -/
theorem one_below_zero : Cond.below.holds (subFlags 1#64 0 (1 - 0) (.ofBits 0)) := by decide
