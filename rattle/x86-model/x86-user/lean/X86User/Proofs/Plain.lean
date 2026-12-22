-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Bare
public import X86User.Machine.UserConfig

/-! User code outside guests runs the plain instruction cycle. -/

@[expose] public section
namespace X86.User
variable {h : UserConfig} {r : Regs}

theorem UserMode.runsPlainly (mode : UserMode h r.system) : r.runsPlainly = true := by
  simp [Regs.runsPlainly, Regs.mutesBreakpoints, mode.notGuest, mode.ring3, mode.noBreakpoints]

theorem UserMode.cycle (mode : UserMode h r.system) (cpu) :
    x86Isa cpu r .instruction = instructionCycle.run cpu r := x86Isa_plain mode.runsPlainly cpu

end X86.User
