-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Bytes
public import X86User.Linux.Kernel

/-! Each mapping of an address space comes from a page of the process. -/

@[expose] public section
namespace X86.User.Linux

theorem State.held {x : State} {p m} (mapped : x.space.get p = some m) :
    ∃ y, x.pages.get p = some y ∧ y.frame = m.frame :=
  have ⟨y, found, e⟩ := Option.map_eq_some_iff.1 mapped
  ⟨y, found, e ▸ rfl⟩

end X86.User.Linux
