-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Monad

/-! `membarrier`. -/

@[expose] public section
namespace X86.User.Linux

/-- Thread `j` is drained. With `syncCore` it first drops the code it fetched early. -/
def membarrierIpi (syncCore : Bool) (j : Nat) : M Unit := do
  when syncCore (request (.flushCode fun _ thread _ => thread == j))
  request (.drainOther j)

/-- As far as threads can tell, the stores of each reach memory at some time during the call. -/
def barrier (threads : State → List Nat) (syncCore : Bool) : M Unit := do
  drain
  let x ← get
  inAnyOrder (membarrierIpi syncCore) (threads x) (threads x).length

/-- A barrier for the caller's address space. Aimed at `oneCpu`, it may reach no other thread. -/
def privateBarrier (syncCore oneCpu : Bool) : M Unit := do
  when ((← get).mmUsers.length != 1 || syncCore)
    (if oneCpu then drain else barrier (·.mmUsers) syncCore)

def expedited : List Nat :=
  [MEMBARRIER_CMD_GLOBAL_EXPEDITED, MEMBARRIER_CMD_PRIVATE_EXPEDITED,
   MEMBARRIER_CMD_PRIVATE_EXPEDITED_SYNC_CORE, MEMBARRIER_CMD_PRIVATE_EXPEDITED_RSEQ]

/-- Each command is one bit, and the query lists them. The command that registers for a barrier has
twice its number. `MEMBARRIER_CMD_GLOBAL` orders all processes and needs no registering, but is
missing under `nohzFull`. -/
def orderThreads (kind flags : Nat) : M U64 := do
  let x ← get
  let oneCpu := kind == MEMBARRIER_CMD_PRIVATE_EXPEDITED_RSEQ && flags == MEMBARRIER_CMD_FLAG_CPU
  if flags != 0 && !oneCpu then fail EINVAL
  else if kind == MEMBARRIER_CMD_QUERY then
    if x.boot.nohzFull then pure 0x3FE#64 else pure 0x3FF#64
  else if kind == MEMBARRIER_CMD_GLOBAL then
    if x.boot.nohzFull then fail EINVAL
    else returnZero (barrier (·.processes.flatMap (·.threads)) (syncCore := false))
  else if expedited.any (2 * · == kind) then
    returnZero (modifyState fun y => { y with barriers := kind / 2 :: y.barriers })
  else if kind == MEMBARRIER_CMD_GLOBAL_EXPEDITED then unmodelled
  else if x.barriers.contains kind then
    returnZero (privateBarrier (kind == MEMBARRIER_CMD_PRIVATE_EXPEDITED_SYNC_CORE) oneCpu)
  else
    demand (kind != MEMBARRIER_CMD_GET_REGISTRATIONS)
    fail (if expedited.contains kind then EPERM else EINVAL)

/-- Registering again does nothing. -/
def membarrier (kind flags : Nat) : M U64 := do
  let global := MEMBARRIER_CMD_GLOBAL_EXPEDITED
  let again := kind == 2 * global && (← get).barriers.contains global
  let result ← orderThreads kind flags
  when (!again && [MEMBARRIER_CMD_GLOBAL, 2 * global].contains kind) do
    drain
    notify (.barrier kind)
  pure result

end X86.User.Linux
