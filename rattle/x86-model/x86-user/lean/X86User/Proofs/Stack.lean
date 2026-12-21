-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Exec.Stack

/-! Memory that holds the pieces of a valid request is an `Initial` stack. -/

@[expose] public section
namespace X86.User.Linux.Stack.Args
variable (q : Args) (top : Nat)

attribute [local simp] AT_NULL AT_PLATFORM AT_RANDOM AT_EXECFN

theorem initial {read : ByteView} (valid : q.valid top = true)
    (stored : ∀ p ∈ q.pieces top, read.Contains p.1 p.2) :
    Initial read (.ofNat 64 (q.rsp top)) q.path q.args q.env (q.fullAuxv top) := by
  simp only [Args.valid, Bool.and_eq_true, List.all_eq_true, ltb_iff] at valid
  obtain ⟨⟨⟨noZero, keys⟩, room⟩, small⟩ := valid
  simp at keys
  simp only [pieces, List.forall_mem_cons] at stored
  have extras : (q.layout top).randomAndPlatform.length = 23 := rfl
  have random : (q.layout top).randomAddr = (q.layout top).stringsAddr / 16 * 16 - 23 := rfl
  have strings : (q.layout top).stringsAddr ≤ top - 8 := Nat.sub_le _ _
  have rsp : (Bits.ofNat 64 (q.rsp top)).toNat = q.rsp top :=
    Nat.mod_eq_of_lt (by unfold Args.rsp; omega)
  exact ⟨q.layout top, {
    aligned := by rw [rsp]; exact Nat.mul_mod_left _ _
    holdsArgBlock := by rw [rsp]; exact stored.1
    holdsExtras := stored.2.1
    holdsStrings := stored.2.2.1
    argBlockFirst := by rw [rsp]; unfold Args.rsp argBlock at *; omega
    stringsLast := by unfold Args.rsp at room; omega
    noZeroByte := fun s h => by simpa using noZero s h
    noZeroKey := by simpa [fullAuxv] using fun a b h => (keys a b h).1
    platform := by simpa [Auxv.Maps, Bits.ofNat, fullAuxv] using fun a b h => (keys a b h).2.1
    random := by simpa [Auxv.Maps, Bits.ofNat, fullAuxv] using fun a b h => (keys a b h).2.2.1
    execfn := by simpa [Auxv.Maps, Bits.ofNat, fullAuxv] using fun a b h => (keys a b h).2.2.2 }⟩

end X86.User.Linux.Stack.Args
