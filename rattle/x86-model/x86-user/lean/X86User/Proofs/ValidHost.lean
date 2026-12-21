-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Exec.PlainHost
public import X86User.Proofs.Tactic
public import X86User.Theorems

/-! `plainHost` is valid. -/

@[expose] public section
namespace X86.User

theorem plain_beyond {e id leaf subleaf} (reg) (beyond : (plainCpu e id).lastLeaf leaf < leaf) :
    (plainLeaves e id leaf subleaf).get reg = 0#32 := by
  have other (x) (within : ¬(plainCpu .manual 0).lastLeaf x < x)
      (same : (plainCpu e id).lastLeaf x = (plainCpu .manual 0).lastLeaf x) : (leaf == x) = false :=
    beq_false_of_ne fun eq => within (same ▸ eq ▸ beyond)
  rw [plainLeaves, other 0 (by decide) rfl, other 1 (by decide) rfl, other 7 (by decide) rfl,
    other 0xB (by decide) rfl, other 0xD (by decide) rfl, other 0x80000000 (by decide) rfl,
    other 0x80000001 (by decide) rfl, other 0x80000008 (by decide) rfl]
  cases reg <;> rfl

theorem plain_config {c e} (few : c < 2 ^ 32) : (plainHost c e).config.Valid e := by
  have fixed (id) : (plainCpu e id).physBits = 52 ∧ (plainCpu e id).saveAreaFits = true ∧
      (plainCpu e id).apicId = Bits.ofNat 32 id := by
    refine ⟨?_, ?_, ?_⟩ <;> rcases e with _ | family <;> (try cases family) <;> kernel_rfl
  have wide (id) := (fixed id).1
  have saves (id) := (fixed id).2.1
  have ids (id) := (fixed id).2.2
  refine ⟨⟨fun _ _ _ => by cases e <;> exact id, fun _ _ n _ _ h => congrArg (·.getD 0#n) h,
    fun _ => ?_, fun _ => ?_, fun _ _ => id, fun _ _ _ => id,
    fun _ _ => rfl, fun _ _ _ => plain_beyond,
    fun _ _ => saves _, fun i j same => ?apart,
    fun _ => Nat.le_of_eq (wide _), fun j (a : Nat) ram => ?ram⟩, fun _ => ?_,
    fun _ _ _ => ?_, fun _ _ _ => rfl, fun _ => rfl,
    fun _ => ⟨fun _ => ?_, fun _ => ?_⟩, nofun, nofun, nofun, nofun, nofun, nofun,
    fun _ _ => leb_iff.1 ?_⟩
  case apart =>
    have : i.val % 2 ^ 32 = j.val % 2 ^ 32 :=
      congrArg BitVec.toNat ((ids i).symm.trans (same.trans (ids j)))
    have : (plainHost c e).lastCore = c := rfl
    omega
  case ram =>
    have : a / 4096 < 2 ^ 40 := ltb_iff.1 ram
    exact (wide j).symm ▸ show a < 2 ^ 52 by omega
  all_goals rcases e with _ | family <;> (try cases family) <;> kernel_rfl

theorem plain_family (e id) : Insn.AmdMsr.family (plainCpu e id) ≠ 0x15 := by
  show (plainModel e).field 8 4 + (plainModel e).field 20 8 ≠ _
  rcases e with _ | family <;> (try cases family) <;> decide

theorem plain_valid {c e} (few : c < 2 ^ 32) : (plainHost c e).Valid e :=
  ⟨plain_config few, by kernel_rfl, fun _ _ => plain_family _ _, rfl, nofun⟩

theorem validHostExists : Theorems.ValidHostExists := fun c e few =>
  .intro (plain_valid (e := e) few).settings fun settings good =>
  ⟨{ plainHost c e with settings }, rfl, rfl, { plain_valid few with settings := good },
    ⟨(plain_config few).config, fun _ _ h => ⟨0, h⟩⟩,
    rfl, fun _ => by rcases e with _ | family <;> (try cases family) <;> kernel_rfl⟩

end X86.User
