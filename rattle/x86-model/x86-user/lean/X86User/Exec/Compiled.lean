-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Machine.Step

/-! What compiled code runs in place of `dropPrefetched`. Lean only. -/

@[expose] public section
namespace X86.User.Compiled

theorem refill_drop (m : Memory Nat) (drops)
    (p : { p : Patched _ _ // p.get = m.prefetched.lookup }) :
    Table.ofPatched (p.1.refill (dropPrefetched m drops).prefetched.get) =
      (dropPrefetched m drops).prefetched :=
  Table.ext _ _ fun a => p.1.get_refill _ a fun empty => by
    have empty : m.prefetched.get a = [] := (congrFun p.2 a).symm.trans empty
    cases a
    · exact congrArg (List.filter _) empty
    · exact empty

def drop (m : Memory Nat) (drops : Nat → Nat → Bool) : Memory Nat :=
  { m with
    prefetched := Quot.liftOn m.prefetched.stored
      (fun p => .ofPatched (p.1.refill (dropPrefetched m drops).prefetched.get))
      fun p q _ => (refill_drop m drops p).trans (refill_drop m drops q).symm }

@[csimp] theorem dropPrefetched_eq : @dropPrefetched = @drop := by
  funext m drops
  rw [drop]
  obtain ⟨p⟩ := m.prefetched.stored
  exact congrArg ({ m with prefetched := · }) (refill_drop m drops p).symm

end X86.User.Compiled
