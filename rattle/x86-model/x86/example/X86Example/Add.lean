-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86

/-! One instruction: its meaning, and its bytes. -/

open X86

/-- `add rax, rcx` -/
def add : Instr :=
  .arithmetic (.alu .add .b64 (.inPlace (.reg (.low .rax) (.reg (.low .rcx)))) .set)

/-- `add` runs from registers `r`, with RIP already past its three bytes. -/
theorem add_rax (c : CpuModel) (r : Regs) :
    ∃ t, add.dispatch ⟨c, r⟩ { r with rip := r.rip + 3 } = .ret ((), t) ∧
      t.gpr.get .rax = r.gpr.get .rax + r.gpr.get .rcx :=
  ⟨_, rfl, rfl⟩

theorem add_encodes : encode (Encode.baseline .long64 []) add = some [0x48, 0x01, 0xC8] := by
  decide +kernel

theorem add_decodes : decodeBytes (Encode.baseline .long64 []) [0x48, 0x01, 0xC8] = some add :=
  encodeDecodes _ _ _ add_encodes
