-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.State

/-! When the process of a thread is the current one. -/

@[expose] public section
namespace X86.User.Linux
variable {i : Nat} {x y : State}

def runsIn (i : Nat) (space : Space) : Bool := space.users.any (·.threads.contains i)

theorem switchTo_own (own : x.threads.contains i = true) : switchTo i x = x := by
  simp only [switchTo, onProcessOf, onProcess, State.focus, State.spaces, List.find?_cons,
    List.any_cons, own, Bool.true_or, bind, Option.bind_some, List.eraseP_cons, cond_true]
  rfl

theorem switchTo_none (none : x.spaces.find? (runsIn i) = none) : switchTo i x = x := by
  erw [switchTo, onProcessOf, onProcess, State.focus, none]
  rfl

theorem switchTo_found {space} (found : x.spaces.find? (runsIn i) = some space) :
    (switchTo i x).threads.contains i = true := by
  have ⟨_, user⟩ := Option.isSome_iff_exists.1
    (List.find?_isSome.2 (List.any_eq_true.1 (List.find?_some found :)))
  erw [switchTo, onProcessOf, onProcess, State.focus, found]
  simp only [bind, Option.bind_some, user]
  exact (List.find?_some user :)

theorem switchTo_alone (alone : x.alone = true) : switchTo i x = x := by
  cases own : x.threads.contains i
  case true => exact switchTo_own own
  exact switchTo_none (by simp_all [-List.contains_eq_mem, State.alone, State.spaces, runsIn])

/-- The process stays current if no process gains or loses a thread. -/
theorem switchTo_kept (sharers : y.sharers = x.sharers) (others : y.otherSpaces = x.otherSpaces)
    (threads : y.threads = x.threads) (current : switchTo i x = x) : switchTo i y = y := by
  cases found : x.spaces.find? (runsIn i) with
  | some => exact switchTo_own (threads ▸ current ▸ switchTo_found found)
  | none =>
    refine switchTo_none ?_
    simpa only [State.spaces, List.find?_eq_none, List.forall_mem_cons, runsIn, List.any_cons,
      sharers, others, threads] using found

end X86.User.Linux
