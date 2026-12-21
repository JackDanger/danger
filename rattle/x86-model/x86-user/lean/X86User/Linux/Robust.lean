-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Futex
public import X86User.Linux.Mm.Touch

/-! Locks that Linux gives up for a thread that ends. An error ends the walk of the robust list. -/

@[expose] public section
namespace X86.User.Linux

/-- The bytes, if they can be read, and the state. Bytes that may or may not fault must be in a free
page, unless `reused`. -/
def probe (a : U64) (size : Nat) (reused : Bool) : M (Option (List Byte) × State) := do
  let found ← peek ⟨a, size, .read⟩
  when (found.1.isNone && !found.2.mustFault .read a) do
    demand (reused || !found.2.mapsAny (.around a size) fun _ => true)
  pure found

/-- An aligned word. One that is not known counts as a fault. -/
def loadWord (a : U64) : M U64 := do
  demand (a.field 0 3 == 0)
  let found ← probe a 8 (reused := false)
  failIf found.1.isNone EFAULT
  pure (Bits.ofBytes 64 (found.1.getD []))

/-- Mark the owner as dead if it is still thread `id`. The result is the value found. -/
def markOwnerDied (id a : U64) (x : State) : M (Bits 32) := do
  failIf (x.mustFault .write a) EFAULT
  change32 a fun v => if heldBy id v then lockWord 0#64 true v.msb else v

/-- The wake at the end of a thread. -/
def wakeOne (key : FutexKey) : M Unit := do
  drain
  let x ← get
  let args := [FUTEX_WAKE, 1, 0, 0, key.mask.toNat].map fun k => .value (Bits.ofNat 64 k)
  let q := Request.syscall .futex (x.futexFileArg key :: args) false
  demand (x.isInternalFutex key || !x.waitingOnMany.any (x.queuedAt · key))
  when (!x.validKey key) (demandCopiesStay (.around key.address 4))
  if x.isExternalFutex key then askEvenIfDying q else void (toWord (wakeWaiters key 1))

/-- A lock that is `pending` was being taken or given up. -/
def handleFutexDeath (id a : U64) (pending inherits : Bool) : M Unit := do
  let key := FutexKey.shared a
  let wake := when (!inherits) (wakeOne key)
  failIf key.malformed EINVAL
  let found ← probe a 4 pending
  demand ((found.1.isSome && found.2.validKey key) || !found.2.hasWaiters key)
  match found.1.map (Bits.ofBytes 32) with
  | none => do
    failIf (!pending || found.2.mustFault .read a) EFAULT
    when (← chance .countsAsMapped) wake
  | some first => do
    let v ← (if heldBy id first then markOwnerDied id a found.2 else pure first)
    when (if heldBy id v then v.msb else pending && (v.field 0 30 == 0 || !v.msb)) wake

/-- Bit 0 of an entry says that its lock inherits priorities. -/
abbrev entryAddress (entry : U64) : U64 := entry &&& ~~~1#64

/-- An entry is visited even if its link faults. -/
def walkRobustList (entry head : U64) (visit : U64 → M Unit) : (left : Nat) → M Unit
  | .zero => pure ()
  | .succ left => when (entryAddress entry != head) do
    let next ← (loadWord (entryAddress entry)).attempt
    visit entry
    walkRobustList (← orFail next) head visit left

/-- The head of the list is three words: the first entry, the distance from an entry to its lock,
and the pending entry or zero. -/
def releaseRobustList (id head : U64) : M Unit := do
  let first ← loadWord head
  let offset ← loadWord (head + 8#64)
  let pending ← loadWord (head + 16#64)
  let release := fun entry taking =>
    handleFutexDeath id (entryAddress entry + offset) taking (entry.bit 0)
  let visit := fun entry => when (entryAddress entry != entryAddress pending) (release entry false)
  walkRobustList first head visit ROBUST_LIST_LIMIT
  when (entryAddress pending != 0#64) (release pending true)

def exitRobustList (t : KernelTask) : M Unit :=
  when (t.robustList != 0#64) (void (releaseRobustList t.tid t.robustList).attempt)

/-- One by one, the locks that inherit priorities lose their owner, which then leaves `ending`. -/
def releasePiLocks (i : Nat) : M Unit := do
  let disown := fun (l : PiLock) => { l with owner := l.owner.filter (· != i) }
  let keys := (← get).piLocks.map (·.key)
  let release := fun k => forM (fun key => modifyState (onPiLock key disown)) ((keys.drop k).take 1)
  inAnyOrder release (List.range keys.length) keys.length
  modifyState fun x =>
    { x with piLocks := x.piLocks.map disown, ending := x.ending.filter (·.thread != i) }

def setRobustList (i : Nat) (head size : U64) : M Unit := do
  demandUserAddress head
  failIf (size != 24#64) EINVAL
  modifyState (updateTask i fun t => { t with robustList := head })

/-- Only the caller's list may be asked for, and only by the number zero. -/
def getRobustList (i : Nat) (thread head size : U64) : M Unit := do
  let x ← get
  demand (thread.field 0 32 == 0)
  copyToUser size (Bits.toBytes 24#64)
  copyToUser head (x.task i).robustList.toBytes

end X86.User.Linux
