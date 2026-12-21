-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.External.Marshal
public import X86User.Linux.Mm.Stack

/-! Waiting on an address, and waking those who wait. -/

@[expose] public section
namespace X86.User.Linux

variable {α : Type}

abbrev FutexKey.malformed (key : FutexKey) : Bool := key.mask == 0#32 || key.address.field 0 2 != 0

/-- A key that is not private to the process and matches any bitset. -/
abbrev FutexKey.shared (a : U64) : FutexKey := ⟨a, false, FUTEX_BITSET_MATCH_ANY⟩

def State.queued (x : State) (i : Nat) : Bool := x.futexQueue.any (·.1 == i)

def unqueue (threads : List Nat) (x : State) : State :=
  { x with futexQueue := x.futexQueue.filter fun y => !threads.contains y.1 }

/-- A wait that was not woken fails if it is `late`, or for a signal that may be gone. -/
def finishWait (i : Nat) (code : Errno) (late : Bool) : M Unit := do
  let x ← getModifyState (unqueue [i])
  failIf (x.queued i && late) ETIMEDOUT
  when (x.queued i && (x.signalPending i || x.spuriouslyWoken.contains i)) (failInterrupted i code)

def wakesSpuriously (i : Nat) : M Bool := do
  if (← get).spuriouslyWoken.contains i then chance .spuriousWake else pure false

/-- Wait for `ready`, a signal or the limit, unless woken for nothing. True if the time is up. -/
def sleepUntil (i : Nat) (time : Option TimeLimit) (ready : State → Bool) : M Bool := do
  let over := fun x => ready x || x.signalPending i
  if ← wakesSpuriously i then pure false
  else
    match time with
    | none => do block over; pure false
    | some d => waitWithTimeout d over

/-- The file and offset, for a shared key in a shared mapping. -/
def State.futexFile (x : State) (key : FutexKey) : Option (U64 × Nat) :=
  if key.isPrivate then none else (x.space.lookup .read key.address.toNat).bind x.fileOffsetAt

/-- A private key is only an aligned user address. A shared one also names a shared mapping, or
writable memory. -/
def State.validKey (x : State) (key : FutexKey) : Bool :=
  let a := key.address.toNat
  a % 4 == 0 && if key.isPrivate then x.isUserAddress key.address
    else (x.space.lookup .write a).isSome || (x.futexFile key).isSome

/-- Only this address space can use it. -/
def State.isInternalFutex (x : State) (key : FutexKey) : Bool :=
  x.validKey key && (x.futexFile key).isNone

/-- Other processes may use it, so the world keeps the queue. -/
def State.isExternalFutex (x : State) (key : FutexKey) : Bool :=
  x.validKey key && (x.futexFile key).isSome

/-- A key that is not internal is undefined. -/
def checkFutexKey (key : FutexKey) : M Unit := do
  failIf key.malformed EINVAL
  demand ((← get).isInternalFutex key)

/-- For a call that reads the word. A key that is not internal must be in read-only memory with no
file, which has no shared keys, and the call fails. -/
def checkWaitKey (key : FutexKey) : M Unit := do
  failIf key.malformed EINVAL
  let x ← get
  when (x.mustFault .read key.address) do
    growToRefused x.mm [.word32 key.address .read]
    fail EFAULT
  when (!x.isInternalFutex key) do
    demand (x.mustFault .write key.address && x.anonymousAt (pageOf key.address))
    fail EFAULT

def enqueueIfEqual (i : Nat) (key : FutexKey) (expected : Bits 32) : M Unit := do
  drain
  let found ← load32 key.address fun v x =>
    if v == expected then { x with futexQueue := x.futexQueue ++ [(i, key)] } else x
  failIf (found != expected) EAGAIN

/-- A thread that has not been woken may leave its queue. Unless `mayEnd` then ends the wait, it
looks the first key up again and joins its queue. -/
def retryWait (i : Nat) (key : FutexKey) (expected : Bits 32) (mayEnd : M Unit) :
    (times : Nat) → M Unit
  | .zero => pure ()
  | .succ times => do
    when (← chance .futexRetry) do
      let x ← getModifyState (unqueue [i])
      when (x.queued i) do
        demand (x.isInternalFutex key)
        mayEnd
        checkWaitKey key
        enqueueIfEqual i key expected
        retryWait i key expected mayEnd times

def joinQueue (i : Nat) (key : FutexKey) (expected : Bits 32) (mayEnd : M Unit) : M Unit := do
  checkWaitKey key
  let times ← choose .retries
  enqueueIfEqual i key expected
  retryWait i key expected mayEnd times

/-- The time may be up, which shows as a reply alone. -/
def mayTimeOut (d : TimeLimit) : M Unit := do
  let late ← awaitReply d.request (fun _ => true) fun _ => true
  failIf late.isSome ETIMEDOUT

/-- Between two attempts the time may be up, or a signal may give `code`. -/
def mayEndWait (i : Nat) (time : Option TimeLimit) (code : Errno) : M Unit := do
  forM mayTimeOut time.toList
  mayBeInterrupted i (fun x => x) code

def futexWait (i : Nat) (key : FutexKey) (expected : Bits 32) (time : Option TimeLimit) :
    M Unit := do
  let code := if time.isSome then ERESTART_RESTARTBLOCK else ERESTARTSYS
  joinQueue i key expected (mayEndWait i time code)
  finishWait i code (← sleepUntil i time (!·.queued i))

def FutexKey.overlaps (a b : FutexKey) : Bool :=
  a.address == b.address && a.isPrivate == b.isPrivate && a.mask &&& b.mask != 0#32

def State.piLock (x : State) (key : FutexKey) : Option PiLock :=
  x.piLocks.find? (·.key.overlaps key)

/-- The first `count` waiters: those in `wakeFirst`, then the oldest. -/
def State.selectWaiters (x : State) (key : FutexKey) (count : Nat) : List Nat :=
  let waiting := (x.futexQueue.filter (·.2.overlaps key)).map (·.1)
  let order := x.wakeFirst.filter waiting.contains ++ waiting.filter (!x.wakeFirst.contains ·)
  if x.isInternalFutex key then order.take count else []

abbrev State.hasWaiters (x : State) (key : FutexKey) : Bool := x.futexQueue.any (·.2.overlaps key)

def State.queuedAt (x : State) (i : Nat) (key : FutexKey) : Bool :=
  x.futexQueue.any fun y => y.1 == i && y.2.overlaps key

def unqueueAt (key : FutexKey) (threads : List Nat) (x : State) : State :=
  { x with futexQueue := x.futexQueue.filter fun y => !(threads.contains y.1 && y.2.overlaps key) }

def waiterCount (x : State) (key : FutexKey) (most : Nat) : U64 :=
  Bits.ofNat 64 (x.selectWaiters key most).length

/-- Those who are queued for a lock that inherits priorities cannot be woken. -/
def wakeWaiters (key : FutexKey) (count : Nat) : M U64 := do
  drain
  let x ← getModifyState fun y => unqueueAt key (y.selectWaiters key count) y
  when (x.piLock key).isSome do
    demand (x.selectWaiters key count).isEmpty
    fail EINVAL
  pure (waiterCount x key count)

/-- Linux looks for a word that is not promised, and may not find it. -/
def lookUpLate (a : U64) : M Unit := do
  demandCopiesStay (.around a 4)
  failIf (!(← chance .countsAsMapped)) EFAULT

/-- A wake may come after the word was freed, and may then fail. If the page may come from a file
when Linux looks it up again, or a call is removing it, the wake may go to the queue of a file. -/
def wakeLate (key : FutexKey) (count : Nat) : M U64 := do
  lookUpLate key.address
  let x ← getMm
  let p := PageRange.around key.address 4
  let fromFile := x.mapsAny p x.isImmovable || !x.remapping.all (·.2.disjoint p)
  if (← chance .wakeFindsFile) && !key.isPrivate && fromFile then
    drain
    mayFail (fail EINVAL)
    return Bits.ofNat 64 (← choose (.upTo count))
  else wakeWaiters key count

/-- No thread may wait on a word that was freed. -/
def futexWake (key : FutexKey) (count : Nat) : M U64 := do
  let most := if 0 <ᵇ count && count <ᵇ 2 ^ 31 then count else 1
  failIf key.malformed EINVAL
  let x ← get
  if x.isInternalFutex key then wakeWaiters key most
  else
    demand (!x.hasWaiters key)
    wakeLate key most

def futexChanges (v : Bits 32) : List (Nat × (Bits 32 → Bits 32)) :=
  [(FUTEX_OP_SET, fun _ => v), (FUTEX_OP_ADD, (· + v)), (FUTEX_OP_OR, (· ||| v)),
   (FUTEX_OP_ANDN, (· &&& ~~~v)), (FUTEX_OP_XOR, (· ^^^ v))]

def futexTests (v : Bits 32) : List (Nat × (Bits 32 → Bool)) :=
  [(FUTEX_OP_CMP_EQ, (· == v)), (FUTEX_OP_CMP_NE, (· != v)), (FUTEX_OP_CMP_LT, (·.slt v)),
   (FUTEX_OP_CMP_LE, (·.sle v)), (FUTEX_OP_CMP_GT, v.slt), (FUTEX_OP_CMP_GE, v.sle)]

/-- Change the word at `to`, wake, and wake there too if the old word passes the test. The stack
does not grow to that word, so it is checked as a shared key. A change that keeps every value only
reads. It may come after the word was freed, if no thread waits on either word, and may then
fail. -/
def futexWakeOp (key : FutexKey) (to : U64) (count more : Nat) (code : Bits 32) : M U64 := do
  let given := (code.slice 12 12).sext 32
  let v := if code.msb then 1#32 <<< given.field 0 5 else given
  let change ← orUnmodelled ((futexChanges v).lookup (code.field 28 3))
  let test ← orUnmodelled ((futexTests ((code.slice 0 12).sext 32)).lookup (code.field 24 4))
  let other := { key with address := to }
  let keeps := key.isPrivate && v == 0#32 && code.field 28 3 != FUTEX_OP_SET
  checkFutexKey key
  checkFutexKey { other with isPrivate := keeps }
  drain
  let found ← peek (.word32 to .read)
  let writable := found.2.isInternalFutex { other with isPrivate := false }
  let idle := fun word => !found.2.hasWaiters word && (found.2.piLock word).isNone
  if keeps && idle other && (writable || idle key) then
    when (!writable) (lookUpLate to)
    futexWake key count
  else
    demand writable
    let old ← (if keeps then orUnmodelled (found.1.map (Bits.ofBytes 32))
      else change32 to change)
    let woken ← futexWake key count
    if test old then pure (woken + (← futexWake other more)) else pure woken

/-- `ahead` says how many of the new waiters go just before a thread at `to`. The rest go last. -/
def mergeWaiters (to : FutexKey) (ahead : List (Nat × Nat)) (new : List (Nat × FutexKey)) :
    List (Nat × FutexKey) → List (Nat × FutexKey)
  | [] => new
  | y :: rest =>
    let count := if y.2.overlaps to then (ahead.lookup y.1).getD 0 else 0
    new.take count ++ y :: mergeWaiters to ahead (new.drop count) rest

/-- Wake the first waiters, and move the next ones to `to`. -/
def wakeAndMove (key : FutexKey) (to : U64) (woken moved : Nat) (ahead : List (Nat × Nat))
    (x : State) : State :=
  let left := unqueue (x.selectWaiters key woken) x
  let threads := left.selectWaiters key moved
  let new := (left.futexQueue.filter (threads.contains ·.1)).map fun y =>
    (y.1, { y.2 with address := to })
  let rest := (unqueue threads left).futexQueue
  { x with futexQueue := mergeWaiters { key with address := to } ahead new rest }

/-- No waiter at `key` may wait on several words, or for a `PiLock`. If both words share a queue in
Linux, those moved may stand anywhere among those at `to`. -/
def prepareRequeue (key : FutexKey) (to : U64) (woken moved : Nat) : M (List (Nat × Nat)) := do
  failIf (2 ^ 31 ≤ᵇ max woken moved) EINVAL
  checkFutexKey key
  checkFutexKey { key with address := to }
  drain
  let x ← get
  demand ((x.piLock key).isNone && !x.waitingOnMany.any (x.queuedAt · key))
  let taken := x.selectWaiters key (woken + moved)
  mapM (fun y => do return (y.1, ← choose (.upTo taken.length)))
    ((unqueue taken x).futexQueue.filter (·.2.address == to))

def futexRequeue (key : FutexKey) (to : U64) (woken moved : Nat) : M U64 := do
  let ahead ← prepareRequeue key to woken moved
  return waiterCount (← getModifyState (wakeAndMove key to woken moved ahead)) key (woken + moved)

/-- Only if the word is as expected. The number reported is left open. -/
def futexCmpRequeue (expected : Bits 32) (key : FutexKey) (to : U64) (woken moved : Nat) :
    M U64 := do
  let ahead ← prepareRequeue key to woken moved
  checkWaitKey key
  let found ← load32 key.address fun v x =>
    if v == expected then wakeAndMove key to woken moved ahead x else x
  let reported ← choose (.upTo (woken + moved))
  failIf (found != expected) EAGAIN
  pure (Bits.ofNat 64 reported)

/-! ## Repeated attempts -/

/-- All attempts but the last may end early. One that joined all its queues may end the call. -/
def retryEarly (attempt : Bool → (Bool → M α) → M α) (mayEnd : M Unit) : (times : Nat) → M α
  | .zero => attempt false fun _ => unmodelled
  | .succ times => do
    attempt (← chance .futexRetry) fun waited => do
      when waited mayEnd
      retryEarly attempt mayEnd times

/-- `attempt` gets the way to wait, which tells whether the time is up. A signal gives `code`. -/
def retryWaiting (i : Nat) (code : Errno)
    (attempt : ((State → Bool) → M Bool) → Bool → (Bool → M α) → M α)
    (time : Option TimeLimit) : M α := do
  retryEarly (attempt (sleepUntil i time)) (mayEndWait i time code) (← choose .retries)

/-! ## Locks that inherit priorities -/

/-- The low 30 bits of a lock name its owner, or are zero. Bit 30 marks a dead owner, bit 31
waiters. -/
def heldBy (id : U64) (v : Bits 32) : Bool := v.field 0 30 == id.toNat

def lockWord (id : U64) (died waiters : Bool) : Bits 32 :=
  id.slice 0 32 ||| Bits.ofFlags 32 [(30, died), (31, waiters)]

/-- A lock is forgotten once no thread is queued. -/
def setPiLock (key : FutexKey) (new : Option PiLock) (x : State) : State :=
  let kept := new.filter fun l => !(l.waiting ++ l.leaving).isEmpty
  { x with piLocks := kept.toList ++ x.piLocks.filter (!·.key.overlaps key) }

def onPiLock (key : FutexKey) (f : PiLock → PiLock) (x : State) : State :=
  setPiLock key ((x.piLock key).map f) x

/-- The word is checked as in `futexWakeOp`. A child of `vfork` and plain waits are left out. -/
def updateLock (key : FutexKey) (f : Bits 32 × State → Bits 32 × State) : M (Bits 32 × State) := do
  checkFutexKey { key with isPrivate := false }
  let y ← update32 key.address f
  demand (!y.2.inVfork && !y.2.hasWaiters key)
  pure y

/-- Thread `j` is `i`, or waits for it through a chain of locks. -/
def State.waitsFor (x : State) (i j : Nat) : (left : Nat) → Bool
  | .zero => j == i
  | .succ left =>
    j == i || x.piLocks.any fun l => l.waiting.contains j && l.owner.any (x.waitsFor i · left)

def State.namedBy (x : State) (v : Bits 32) : Option Nat :=
  ((x.tasks ++ x.ending).find? (heldBy ·.tid v)).map (·.thread)

/-- What thread `i` waits for, if `v` names the owner or marks it as dead. -/
def State.lockToJoin (x : State) (i : Nat) (key : FutexKey) (v : Bits 32) : Option PiLock :=
  let named := x.namedBy v
  ((x.piLock key).or (named.map (⟨key, some ·, [], []⟩))).filter fun l =>
    l.owner != some i && if heldBy 0#64 v then v.bit 30 else named.isSome && named == l.owner

def State.lockIsFree (x : State) (key : FutexKey) (v : Bits 32) : Bool :=
  (x.piLock key).isNone && heldBy 0#64 v

/-- Take a free lock, or join the queue. The first to join marks the word. -/
def enterLock (i : Nat) (key : FutexKey) (y : Bits 32 × State) : Bits 32 × State :=
  let taken := lockWord (y.2.task i).tid (y.1.bit 30) false
  match y.2.lockToJoin i key y.1 with
  | none => (if y.2.lockIsFree key y.1 then taken else y.1, y.2)
  | some l => (y.1.setBit 31 (y.1.msb || (y.2.piLock key).isNone),
    setPiLock key (some { l with waiting := l.waiting ++ [i] }) y.2)

/-- False if the lock was free. Unless it is free or names the caller, there must be a `lockToJoin`
or a dying process, and its owner must not wait for the caller. -/
def joinLock (i : Nat) (key : FutexKey) : M Bool := do
  let y ← updateLock key (enterLock i key)
  let lock := y.2.lockToJoin i key y.1
  failIf (heldBy (y.2.task i).tid y.1) EDEADLK
  demand (lock.isSome || y.2.lockIsFree key y.1 || y.2.dying)
  demand (!lock.any (·.owner.any (y.2.waitsFor i · y.2.piLocks.length)))
  pure lock.isSome

/-- The first in `wakeFirst`, or else the oldest. -/
def State.firstOf (x : State) (threads : List Nat) : Option Nat :=
  (x.wakeFirst.find? threads.contains).or threads.head?

/-- Until an owner has taken the lock, the first waiter may take it. -/
def State.lockIsFor (x : State) (i : Nat) (key : FutexKey) : Bool :=
  (x.piLock key).any fun l =>
    l.owner == some i || (l.owner.all l.waiting.contains && x.firstOf l.waiting == some i)

def stopWaiting (i : Nat) (key : FutexKey) (y : Bits 32 × State) : Bits 32 × State :=
  let overtakes := y.2.lockIsFor i key && (y.2.piLock key).any (·.owner != some i)
  let died := y.1.bit 30 || (y.2.piLock key).any (·.owner.isNone)
  let left := fun (l : PiLock) => { l with
    owner := if overtakes then some i else l.owner
    waiting := l.waiting.filter (· != i), leaving := i :: l.leaving }
  (if overtakes then lockWord (y.2.task i).tid died true else y.1, onPiLock key left y.2)

/-- True if the thread has the lock. -/
def leaveLock (i : Nat) (key : FutexKey) : M Bool := do
  let y ← update32 key.address (stopWaiting i key)
  modifyState (onPiLock key fun l => { l with leaving := l.leaving.filter (· != i) })
  pure (y.2.lockIsFor i key)

/-- A waiter that leaves `early` and without the lock tries `again`. One that leaves later without
it fails with EAGAIN, unless it `waits`. -/
def tryLock (i : Nat) (key : FutexKey) (waits : Bool) (sleep : (State → Bool) → M Bool)
    (early : Bool) (again : Bool → M Unit) : M Unit := do
  when (← joinLock i key) do
    let late ← (if early then pure false else sleep (·.lockIsFor i key))
    when (!(← leaveLock i key)) do
      failIf (!early && !waits) EAGAIN
      failIf late ETIMEDOUT
      if early then again true else failInterrupted i ERESTARTNOINTR

def futexLockPi (i : Nat) (key : FutexKey) (realtime : Bool) (limit : U64) : M Unit := do
  retryWaiting i ERESTARTNOINTR (tryLock i key true) (← readTimeLimit realtime true limit)

def futexTrylockPi (i : Nat) (key : FutexKey) : M Unit := do
  retryEarly (tryLock i key false fun _ => pure false) (pure ()) (← choose .retries)

/-- Name the next owner, or free the lock. -/
def passLock (key : FutexKey) (y : Bits 32 × State) : Bits 32 × State :=
  match (y.2.piLock key).bind (y.2.firstOf ·.waiting) with
  | none => (0#32, setPiLock key none y.2)
  | some j => (lockWord (y.2.task j).tid false true, onPiLock key ({ · with owner := some j }) y.2)

def loadHeld (i : Nat) (key : FutexKey) : M (Bits 32) := do
  demand (!key.malformed)
  let seen ← load32 key.address fun _ x => x
  failIf (!heldBy ((← get).task i).tid seen) EPERM
  pure seen

/-- The word must stay as it is, and the caller must be the owner. -/
def futexUnlockPi (i : Nat) (key : FutexKey) : M Unit := do
  let seen ← loadHeld i key
  let y ← updateLock key (passLock key)
  demand (y.1 == seen && (y.2.piLock key).all (·.owner == some i))

/-! ## The call -/

inductive FutexOp
  | wait (realtime absolute : Bool)
  | lockPi (realtime : Bool)
  | wake | wakeOp | requeue | cmpRequeue | trylockPi | unlockPi

def FutexOp.decode (command : Nat) : Option FutexOp :=
  [(FUTEX_WAIT, .wait false false), (FUTEX_WAIT_BITSET, .wait false true),
   (FUTEX_WAIT_BITSET + FUTEX_CLOCK_REALTIME, .wait true true), (FUTEX_WAKE, .wake),
   (FUTEX_WAKE_BITSET, .wake), (FUTEX_REQUEUE, .requeue), (FUTEX_CMP_REQUEUE, .cmpRequeue),
   (FUTEX_WAKE_OP, .wakeOp), (FUTEX_LOCK_PI, .lockPi true), (FUTEX_LOCK_PI2, .lockPi false),
   (FUTEX_LOCK_PI2 + FUTEX_CLOCK_REALTIME, .lockPi true), (FUTEX_TRYLOCK_PI, .trylockPi),
   (FUTEX_UNLOCK_PI, .unlockPi)].lookup command

/-- Linux's other commands move waiters to a lock, and are undefined. Unknown ones fail, some after
the time is read. -/
def decodeOrFail (command : Nat) (limit : U64) : M FutexOp :=
  match FutexOp.decode command with
  | some op => pure op
  | none => do
    let clocked := fun (l : List Nat) => l.any (· + FUTEX_CLOCK_REALTIME == command)
    demand (![FUTEX_WAIT_REQUEUE_PI, FUTEX_CMP_REQUEUE_PI].contains command
      && !clocked [FUTEX_WAIT_REQUEUE_PI])
    when (clocked [FUTEX_WAIT, FUTEX_LOCK_PI] && limit != 0#64) (void (pinTimespec limit))
    fail ENOSYS

def internalFutex (i : Nat) (key : FutexKey) (v limit to last : U64) : FutexOp → M U64
  | .wait realtime absolute => do
    returnZero (futexWait i key (v.slice 0 32) (← readTimeLimit realtime absolute limit))
  | .wake => futexWake key (v.field 0 32)
  | .wakeOp => futexWakeOp key to (v.field 0 32) (limit.field 0 32) (last.slice 0 32)
  | .requeue => futexRequeue key to (v.field 0 32) (limit.field 0 32)
  | .cmpRequeue => futexCmpRequeue (last.slice 0 32) key to (v.field 0 32) (limit.field 0 32)
  | .lockPi realtime => returnZero (futexLockPi i key realtime limit)
  | .trylockPi => returnZero (futexTrylockPi i key)
  | .unlockPi => returnZero (futexUnlockPi i key)

/-! ## Queues of the world -/

/-- The key as the world sees it. Only keys with a file are sent. -/
def State.futexFileArg (x : State) (key : FutexKey) : Arg :=
  let place := (x.futexFile key).getD (0#64, 0)
  .fileOffset place.1 (Bits.ofNat 64 place.2)

/-- Linux can change the word. -/
def State.isWritableExternal (x : State) (key : FutexKey) : Bool :=
  x.isExternalFutex key && (x.space.lookup .write key.address.toNat).isSome

/-- An unused time or second address is zero. An unused last argument is the full mask, or zero for
a requeue. An unlock sends the word that it saw as the time. Looking up the first word may fail
before the second address is checked. -/
def externalFutex (i : Nat) (x : State) (key : FutexKey) (command : Nat) (v limit to last : U64)
    (op : FutexOp) : M U64 :=
  let int := fun w => Arg.value (Param.int.truncate w)
  let args := fun a b c => [x.futexFileArg key, int (Bits.ofNat 64 command), int v, a, b, int c]
  let ask := askWhile i .futex .small
  let plain := fun kept time => ask kept (args time (int 0#64) (key.mask.zext 64))
  let timed := fun kept => do
    if limit == 0#64 then plain kept (int 0#64) else plain kept (.input (← pinTimespec limit))
  let other := { key with address := to }
  let both := fun kept c => ask kept (args (int limit) (x.futexFileArg other) c)
  let move := fun expected => do
    failIf (v.bit 31 || limit.bit 31) EINVAL
    when (to.field 0 2 != 0) (failAmong EINVAL [EFAULT])
    demand (x.isExternalFutex other)
    both (fun y => [key, other].all y.isExternalFutex) expected
  match op with
  | .wait _ _ => timed (·.isExternalFutex key)
  | .wake => plain (fun _ => true) (int 0#64)
  | .wakeOp => do
    demand (x.isExternalFutex other)
    both (fun y => y.isExternalFutex key && y.isWritableExternal other) last
  | .requeue => move 0#64
  | .cmpRequeue => move last
  | .lockPi _ => timed (·.isWritableExternal key)
  | .trylockPi => plain (·.isWritableExternal key) (int 0#64)
  | .unlockPi => do
    let seen ← loadHeld i key
    plain (·.isWritableExternal key) (int (seen.zext 64))

def futex (i : Nat) (a futexOp v limit to last : U64) : M U64 := do
  let command := (futexOp &&& ~~~FUTEX_PRIVATE_FLAG).field 0 32
  let masked := [FUTEX_WAIT_BITSET, FUTEX_WAKE_BITSET].contains (command % FUTEX_CLOCK_REALTIME)
  let mask := if masked then last.slice 0 32 else FUTEX_BITSET_MATCH_ANY
  let key : FutexKey := ⟨a, has futexOp FUTEX_PRIVATE_FLAG, mask⟩
  let x ← get
  let op ← decodeOrFail command limit
  if x.isExternalFutex key && mask != 0#32 then externalFutex i x key command v limit to last op
  else internalFutex i key v limit to last op

/-! ## Waiting on several words -/

/-- A key and the value expected. -/
abbrev FutexWait := FutexKey × Bits 32

/-- The queues that the thread joins before it finds a word changed. -/
def joinWhileEqual (i : Nat) : List FutexWait → M (List FutexKey)
  | [] => pure []
  | w :: rest => do
    match ← (enqueueIfEqual i w.1 w.2).attempt with
    | .error _ => pure []
    | .ok _ => return w.1 :: (← joinWhileEqual i rest)

/-- The last place at which the thread was woken. -/
def leaveQueues (i : Nat) (keys : List FutexKey) : M (Option Nat) := do
  let kept ← mapM (fun key => do return (← getModifyState (unqueueAt key [i])).queuedAt i key) keys
  modifyState fun x => { x with waitingOnMany := x.waitingOnMany.filter (· != i) }
  pure ((kept.zipIdx.filter (!·.1)).map (·.2)).getLast?

/-- A thread that leaves `early` and unwoken tries `again`. It may have met a fault, and reads that
word again. -/
def tryWaitv (i : Nat) (waits : List FutexWait) (sleep : (State → Bool) → M Bool)
    (early : Bool) (again : Bool → M U64) : M U64 := do
  forM (checkFutexKey ·.1) waits
  let skipped ← choose (.upTo (if early then waits.length else 0))
  modifyState fun x => { x with waitingOnMany := i :: x.waitingOnMany }
  let keys ← joinWhileEqual i (waits.take (waits.length - skipped))
  let changed := keys.length + skipped != waits.length
  let late ← (if early || changed then pure false else sleep fun x => !keys.all (x.queuedAt i))
  match ← leaveQueues i keys with
  | some place => pure (Bits.ofNat 64 place)
  | none => do
    failIf changed EAGAIN
    failIf late ETIMEDOUT
    forM (fun w => void (load32 w.1.address fun _ x => x)) ((waits.drop keys.length).take 1)
    if early then again (skipped == 0) else failInterrupted i ERESTARTSYS

/-- An entry is three words: the value, the address and the flags. -/
def readWaits (a : U64) (count : Nat) : M (List FutexWait) := do
  let bytes ← pinRead a (24 * count)
  unpinReads
  let word := fun k offset => u64At ((bytes.drop (24 * k + offset)).take 8) 0
  demand ((List.range count).all fun k => word k 16 &&& (FUTEX2_NUMA ||| FUTEX2_MPOL) == 0#64)
  failIf ((List.range count).any fun k =>
    !hasFlags (word k 16) FUTEX2_SIZE_U32 FUTEX_PRIVATE_FLAG || (word k 0).field 32 32 != 0) EINVAL
  pure ((List.range count).map fun k =>
    (⟨word k 8, has (word k 16) FUTEX_PRIVATE_FLAG, FUTEX_BITSET_MATCH_ANY⟩, (word k 0).slice 0 32))

/-- The world gets the time, the clock and the words with their values, if it has all the queues.
Otherwise it must have none, and the keys must differ. -/
def futexWaitv (i : Nat) (a : U64) (count flags : Nat) (limit : U64) (clock : Nat) : M U64 := do
  failIf (flags != 0 || count == 0 || FUTEX_WAITV_MAX <ᵇ count || a == 0#64
    || (limit != 0#64 && CLOCK_MONOTONIC <ᵇ clock)) EINVAL
  let time ← readTimeLimit (clock == CLOCK_REALTIME) true limit
  let waits ← readWaits a count
  let x ← get
  let outside := fun (y : State) => waits.all (y.isExternalFutex ·.1)
  let words := waits.flatMap fun w => [x.futexFileArg w.1, .value (w.2.zext 64)]
  if outside x then
    askWhile i .futex_waitv .small outside
      (.input (time.toList.flatMap (·.timespec)) :: .value (Bits.ofNat 64 clock) :: words)
  else
    demand (waits.all fun w => waits.countP (·.1.overlaps w.1) == 1)
    retryWaiting i ERESTARTSYS (tryWaitv i waits) time

end X86.User.Linux
