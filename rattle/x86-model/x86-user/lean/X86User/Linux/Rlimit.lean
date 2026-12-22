-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.External.Marshal

/-! Resource limits. The world keeps them, except the soft limit on the stack and `fdLimit`. -/

@[expose] public section
namespace X86.User.Linux

/-- `getrlimit` or `prlimit64`. The stack's soft limit is `stack.limit`, whatever the world says. -/
def getRlimit (resource old : U64) (world : M U64) : M U64 := do
  let result ← world
  when (resource.field 0 32 == RLIMIT_STACK && old != 0#64) do
    store old (← get).stack.limit.toBytes
  pure result

/-- Only a lone thread may change the soft limit on the stack. Linux stores the old limit at `old`
after the change, so the stack must have reached that. -/
def setRlimit (resource new old : U64) (world : M U64) : M U64 :=
  if resource.field 0 32 != RLIMIT_STACK || new == 0#64 then world
  else do
    let limit := u64At (← copyFromUser new 16) 0
    when (old != 0#64) (void (pinRead old 16))
    let x ← get
    demand (x.stack.limit == limit
      || (!x.inVfork && x.singleThreaded && !x.mayGrowTo (pageOf old)))
    let result ← world
    modifyMm fun y => { y with stack.limit := limit }
    pure result

/-- If `who` is the calling thread, the request shows zero instead. -/
def prlimit (i : Nat) (who resource new old : U64) : M U64 := do
  let own := ((← get).task i).tid
  let world := fun shown => external i .prlimit64 [shown, resource, new, old]
  if who == own || who == 0#64 then setRlimit resource new old (getRlimit resource old (world 0#64))
  else world who

end X86.User.Linux
