-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Interface
public import X86User.Machine.KernelOps

/-! The choices of Linux, for a kernel with any state. -/

@[expose] public section
namespace X86.User.Linux

def choose {κ : Type} (c : KernelChoice) : KernelProg interface κ c.Ans :=
  request (I := interface) (.choose c)

end X86.User.Linux
