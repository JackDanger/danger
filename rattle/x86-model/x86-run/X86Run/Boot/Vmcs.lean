-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86.Chip.VmxValid

/-! Intel does not document how a VMCS is stored. Here each field has a word of its own. -/
namespace X86.Boot
open Insn
variable {kept : Nat → Bits 64} {v w : Vmcs} {fs : List Nat}

def pack (kept : Nat → Bits 64) (v : Vmcs) : List Nat → Nat
  | [] => 0
  | f :: fs => (v.get f &&& kept f).toNat + 2 ^ 64 * pack kept v fs

def unpack (kept : Nat → Bits 64) : List Nat → Nat → List (Nat × Bits 64)
  | [], _ => []
  | f :: fs, x => (f, BitVec.ofNat 64 x &&& kept f) :: unpack kept fs (x / 2 ^ 64)

def stored (fs : List Nat) (f : Nat) : Bits 64 :=
  if f ∈ fs then bitsBelow (Vmcs.width f) else 0#64

def layout (capability : Nat → Bits 64) (fs : List Nat) : VmxSupport where
  capability
  kept := stored fs
  undocumented _ := false
  write v _ := BitVec.ofNat _ (pack (stored fs) v fs)
  read image :=
    let held := unpack (stored fs) fs image.toNat
    ⟨held, image != BitVec.ofNat _ (pack (stored fs) ⟨held, false⟩ fs)⟩

theorem pack_lt : pack kept v fs < 2 ^ (64 * fs.length) := by
  induction fs with
  | nil => simp [pack]
  | cons f fs ih =>
    have : (v.get f &&& kept f).toNat < 2 ^ 64 := BitVec.isLt _
    rw [pack, List.length_cons, Nat.mul_succ, Nat.pow_add]
    omega

theorem pack_congr (h : ∀ f ∈ fs, v.get f &&& kept f = w.get f &&& kept f) :
    pack kept v fs = pack kept w fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih => rw [pack, pack, h f (.head _), ih fun g m => h g (.tail _ m)]

theorem get_unpack (f b) : Vmcs.get ⟨unpack kept fs (pack kept v fs), b⟩ f =
    if f ∈ fs then v.get f &&& kept f else 0#64 := by
  induction fs with
  | nil => rfl
  | cons g fs ih =>
    have lt : (v.get g &&& kept g).toNat < 2 ^ 64 := BitVec.isLt _
    have rest : pack kept v (g :: fs) / 2 ^ 64 = pack kept v fs := by rw [pack]; omega
    have low : BitVec.ofNat 64 (pack kept v (g :: fs)) = v.get g &&& kept g :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, pack]; unfold Bits.toNat at *; omega)
    rw [unpack, rest, low]
    by_cases same : f = g
    · simp [Vmcs.get, same, BitVec.and_assoc]
    · simpa [Vmcs.get, List.lookup, beq_false_of_ne same, same] using ih

theorem unpack_kept (f x b) : Bits.subsetOf (Vmcs.get ⟨unpack kept fs x, b⟩ f) (kept f) := by
  induction fs generalizing x with
  | nil => simp [unpack, Vmcs.get, Bits.subsetOf]
  | cons g fs ih =>
    by_cases same : f = g
    · simp [unpack, Vmcs.get, Bits.subsetOf, same, BitVec.and_assoc]
    · simpa [unpack, Vmcs.get, List.lookup, beq_false_of_ne same] using ih _

variable {capability : Nat → Bits 64}

set_option exponentiation.threshold 32704 in
theorem layout_reads (page : (capability VmxMsr.basic).field 32 13 = 4096) (few : fs.length ≤ 511) :
    (layout capability fs).Reads (layout capability fs) := by
  have whole (image) : (layout capability fs).inRegion image = image := by
    have : (layout capability fs).regionBytes = 4096 := page
    simp [VmxSupport.inRegion, this, Bits.zext, Bits.slice]
  have written (v old) : ((layout capability fs).write v old).toNat = pack (stored fs) v fs :=
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le pack_lt (Nat.pow_le_pow_right (by decide) (by omega)))
  refine ⟨rfl, fun v old => ?_, fun v old f => ?_⟩ <;> rw [whole]
  · have := written v old
    simp only [layout] at this ⊢
    rw [this, pack_congr (v := ⟨unpack .., false⟩) (w := v) fun f m => by
      simp [get_unpack, m, BitVec.and_assoc]]
    exact bne_self_eq_false _
  · show Vmcs.get ⟨unpack _ _ ((layout capability fs).write v old).toNat, _⟩ f =
      v.get f &&& stored fs f &&& stored fs f
    rw [written, get_unpack]
    split <;> simp [stored, BitVec.and_assoc, *]

theorem layout_valid {c : CpuModel} (same : c.vmx = layout capability fs) (coherent : c.vmxCoherent)
    (listed : ∀ f ∈ fs, (f, true) ∈ c.listedFields) : c.ValidVmx := by
  refine ⟨coherent, fun f h => listed f ?_, ?_, ?_⟩ <;> rw [same] at *
  · exact Decidable.byContradiction fun no => by simp [VmxSupport.hasField, layout, stored, no] at h
  · exact fun image h => ⟨_, image, congrArg _ (by simpa [layout] using h)⟩
  · exact fun _ _ => unpack_kept ..

end X86.Boot
