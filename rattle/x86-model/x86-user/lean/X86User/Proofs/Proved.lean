-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86.Proofs.Proved
import X86User

/-! The build fails here if a statement has no proof, the library uses extra axioms, or a system
call has no number of its own. -/

run_cmd X86.checkProved `X86User

example (call : X86.User.Sysno) : X86.User.Sysno.decode call.number = some call := by
  cases call <;> decide +kernel
