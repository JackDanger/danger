-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86.Chip.Claim

/-! The family that CPUID names, if the model knows it. A hypervisor may name another. -/
namespace X86

def CpuModel.chip (c : CpuModel) : Option Chip := c.vendor.chips.find? (·.includes c.modelLeaf.eax)

def CpuModel.evidence (c : CpuModel) : Evidence := c.chip.elim .manual .measured

end X86
