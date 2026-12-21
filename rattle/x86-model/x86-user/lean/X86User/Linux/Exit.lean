-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Children
public import X86User.Linux.Robust

/-! The end of a thread or process. -/

@[expose] public section
namespace X86.User.Linux

variable {α : Type}

def setTidAddress (i : Nat) (a : U64) : M U64 := do
  pure ((← getModifyState (updateTask i fun t => { t with clearChildTid := a })).task i).tid

/-- The last mask is kept, unless a call that waits under another mask was cut short or the thread
was told to end. -/
def removeTask (i : Nat) (x : State) : State :=
  let id := (x.task i).tid
  let stack := (x.task i).altStack.size
  let last := (x.tasks.filter (·.thread == i)).map fun t =>
    (t.tid, if t.savedMask.isNone && !x.dying then some t.blocked else none)
  { x with tasks := x.tasks.filter (·.thread != i), picked := none
           ending := x.tasks.filter (·.thread == i) ++ x.ending.filter (·.thread != i)
           lastMasks := last ++ x.lastMasks.filter (·.1 != id)
           lastStacks := stack :: x.lastStacks.filter (· != stack)
           pending := x.pending.filter fun g => g.processDirected || g.target != id }

def unpinAndDrain : M Unit := do
  request (.unpin fun _ => false)
  drain

/-- The last user of the space may leave alone the word to clear, which shows if it is shared. A
dying process counts as leaving a private word, unless it `endsLate` or `vfork` made it. With
no other thread and no shared mapping no one can see the store, so a bad word is passed over. -/
def leavesWord (x : State) (t : KernelTask) : M Bool :=
  let key := FutexKey.shared t.clearChildTid
  let last := (x.current :: x.sharers).all fun y => y.dying || y.tasks.isEmpty
  let prompt := x.dying && !x.endsLate && !x.inVfork
  let unseen := x.sharers.isEmpty && x.tasks.all (·.thread == t.thread) && !x.files.any (·.shared)
  if last && x.sharedAt key.address.toNat 4 then chance .lastUser
  else pure ((prompt && x.isInternalFutex key) || (unseen && !x.validKey key))

/-- What Linux does to memory at the end of a thread. It ignores a fault on the word to clear. In a
`dying` process no waiter returns with a lock. -/
def releaseThreadMemory (t : KernelTask) (dying : Bool) : M Unit := do
  exitRobustList t
  when (!dying) (releasePiLocks t.thread)
  when (t.clearChildTid != 0#64) do
    let x ← get
    when (!(← leavesWord x t)) do
      growToRefused x.mm [.word32 t.clearChildTid .write]
      when (!x.mustFault .write t.clearChildTid || t.clearChildTid.field 0 2 != 0)
        (store32 t.clearChildTid 0#32)
      wakeOne (.shared t.clearChildTid)

/-- The state without the current process, unless it is the last. -/
def dropProcess (x : State) : State := ((x.focus x.spacesLeft fun _ => true).map pruneCache).getD x

/-- A process ends with its last thread, and the run with the last process. -/
def threadEnd (i : Nat) (status : ExitStatus) (x : State) : ThreadEnd interface State :=
  let left :=
    { removeTask i x with threads := x.threads.filter (· != i), family := x.familyWithout i }
  let final := x.groupExit.getD status
  let root := if x.isRoot then some final else x.rootStatus
  if !left.threads.isEmpty then ⟨left, some .threadExited, none⟩
  else
    ⟨{ dropProcess left with rootStatus := root }, some (.finished final),
      if x.alone then root else none⟩

/-- If the first process is alone, the run ends without waiting for its other threads. -/
def processEnd (i : Nat) (status : ExitStatus) (x : State) : ThreadEnd interface State :=
  let ending := setGroupExit status x
  if x.isRoot && x.alone then ⟨x, none, ending.groupExit⟩ else threadEnd i status ending

/-- The world takes a last look at what was stored in files. -/
def syncFiles : M Unit := do
  when (← get).writesFiles (askEvenIfDying .syncAtExit)

def syncAndExit (i : Nat) (status : ExitStatus) : M α := do
  syncFiles
  .exit (.thread (processEnd i status))

def exitThread (i : Nat) (status : ExitStatus) : M α := do
  unpinAndDrain
  let x ← getModifyState (removeTask i)
  releaseThreadMemory (x.task i) x.dying
  if (removeTask i x).tasks.isEmpty then syncAndExit i status
  else .exit (.thread (threadEnd i status))

/-- Files may be written, other processes are left, or the end of a thread in `tasks` touches memory
or may cut a call. -/
def State.exitObservable (x : State) : Bool :=
  x.writesFiles || !x.alone
    || x.tasks.any fun t => t.clearChildTid != 0#64 || t.robustList != 0#64 || t.exposed

/-- The world may hear of the end before any thread does. -/
def endProcess (i : Nat) (status : ExitStatus) : M α := do
  unpinAndDrain
  when (← chance .endHeard) (notify (.ending (some status)))
  let x ← getModifyState fun y => if y.dying then y else setGroupExit status y
  if x.dying then exitThread i status
  else
    releaseThreadMemory (x.task i) (dying := true)
    syncAndExit i status

/-- If `exitObservable`, threads end one by one, each when it would next leave the kernel. The first
caller ends the process, unless it is already dying. -/
def exitGroup (i : Nat) (status : ExitStatus) : M α := do
  let x ← get
  if x.dying then exitThread i status
  else if x.exitObservable then endProcess i status
  else .exit (.thread fun y => processEnd i status { y with groupExit := none })

end X86.User.Linux
