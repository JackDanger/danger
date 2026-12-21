-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86.Proofs.Proved
import X86Run.Boot.Main
import X86Run.Run.Main

/-! The build fails here if the runner uses extra axioms. -/

run_cmd X86.checkProved `X86Run
