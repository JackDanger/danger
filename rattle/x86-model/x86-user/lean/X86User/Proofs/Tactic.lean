-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public meta import Lean.Elab.Tactic.Basic

/-! A tactic for equations that hold by evaluation. -/

@[expose] public section
namespace X86.User

open Lean Elab Tactic in
/-- Closes `a = b` with `Eq.refl a`. Only the kernel checks it, by evaluating both sides. -/
elab "kernel_rfl" : tactic => liftMetaFinishingTactic fun goal => do
  let_expr Eq _ a _ := ← goal.getType' | throwError "the goal is not an equation"
  let proof ← Meta.mkAppM ``eagerReduce #[← Meta.mkEqRefl a]
  goal.assign (← Meta.mkExpectedTypeHint proof (← goal.getType))

end X86.User
