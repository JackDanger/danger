-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

/-! Offsets in the frame of a handler (`rt_sigframe`). -/

@[expose] public section
namespace X86.User.Linux.Sigframe

abbrev pretcode : Nat := 0
abbrev uc : Nat := 8
abbrev link : Nat := 16
abbrev stack : Nat := 24
abbrev gregs : Nat := 48
abbrev rip : Nat := 176
abbrev eflags : Nat := 184
abbrev segments : Nat := 192
abbrev err : Nat := 200
abbrev trapno : Nat := 208
abbrev oldmask : Nat := 216
abbrev cr2 : Nat := 224
abbrev fpstate : Nat := 232
abbrev sigmask : Nat := 304
abbrev info : Nat := 312

end X86.User.Linux.Sigframe
