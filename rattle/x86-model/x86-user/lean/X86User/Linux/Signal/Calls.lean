-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.External.Marshal
public import X86User.Linux.Mm.Touch
public import X86User.Linux.Return

/-! The calls about signals. Those that let a program notice one show as notices. -/

@[expose] public section
namespace X86.User.Linux

/-- Null stands for no buffer. -/
def putUnlessNull (a : U64) (bytes : List Byte) : M Unit := when (a != 0#64) (copyToUser a bytes)

def readSigset (a size : U64) : M U64 := do
  failIf (size != 8#64) EINVAL
  let set ← copyFromUser a 8
  unpinReads
  pure (u64At set 0)

def knownFlags : U64 :=
  SA_NOCLDSTOP ||| SA_NOCLDWAIT ||| SA_SIGINFO ||| SA_EXPOSE_TAGBITS ||| SA_RESTORER ||| SA_ONSTACK
    ||| SA_RESTART ||| SA_NODEFER ||| SA_RESETHAND

/-- Unknown flags are dropped. So are pending signals now ignored, and declined children. -/
def setAction (signo : Signo) (bytes : List Byte) (x : State) : State :=
  let a : Sigaction :=
    ⟨u64At bytes 0, u64At bytes 8 &&& knownFlags, u64At bytes 16, blockable (u64At bytes 24)⟩
  let y := forgetIfDeclined { x with actions := x.actions.set signo a }
  if y.disposition signo == .ignore then flushSignals [signo] y else y

/-- The result is the old state. An action that a filter froze can be neither changed nor read. -/
def changeAction (signo : Signo) (f : State → State) : M State := do
  let frozen := fun (x : State) => has (x.actions.get signo).flags SA_IMMUTABLE
  let x ← getModifyState fun y => if frozen y then y else f y
  failIf (frozen x) EINVAL
  pure x

def copyOutSigaction (signo : Signo) (old : U64) (x : State) : M Unit :=
  let a := x.actions.get signo
  putUnlessNull old ([a.handler, a.flags, a.restorer, a.mask].flatMap Bits.toBytes)

def sigaction (signo : Signo) (new old size : U64) : M Unit := do
  let valid := validSigno signo
  failIf (size != 8#64) EINVAL
  if new == 0#64 then
    failIf (!valid) EINVAL
    copyOutSigaction signo old (← changeAction signo fun x => x)
  else
    let bytes ← copyFromUser new 32
    failIf (!valid || unblockable.contains signo) EINVAL
    drain
    let x ← changeAction signo (setAction signo bytes)
    notify (.sigaction signo bytes)
    copyOutSigaction signo old x

def newMask (how : Nat) (mask set : U64) : U64 :=
  if how == SIG_BLOCK then mask ||| set else if how == SIG_UNBLOCK then mask &&& ~~~set else set

/-- Linux reads the set before it looks at `how`, so a bad one probes the address. -/
def sigprocmask (A : Allocator) (i how : Nat) (new old size : U64) : M Unit := do
  let mask := ((← get).task i).blocked
  failIf (size != 8#64) EINVAL
  when (new != 0#64) do
    when (SIG_SETMASK <ᵇ how) do
      probeReadable A new
      fail EINVAL
    let set := u64At (← copyFromUser new 8) 0
    modifyState (changeMask i (·.setBlocked (newMask how mask set)))
    notify (.sigprocmask how set)
  putUnlessNull old mask.toBytes

def sigpending (i : Nat) (set size : U64) : M Unit := do
  let x ← get
  let held :=
    sigset ((x.pending.filter (isFor (x.task i).tid)).map (·.signo)) &&& (x.task i).blocked
  failIf (8 <ᵇ size.toNat) EINVAL
  notify .sigpending
  copyToUser set (held.toBytes.take size.toNat)

def sigaltstack (i : Nat) (sp new old : U64) : M Unit := do
  let s := ((← get).task i).altStack
  let flags := flagIf (s.inUse sp) SS_ONSTACK ||| flagIf (s.size == 0#64) SS_DISABLE
    ||| flagIf s.autoDisarm SS_AUTODISARM
  when (new != 0#64) do
    let wanted := AltStack.read (← copyFromUser new 24)
    failIfSome (s.errno wanted sp (← getModifyState (setAltStack i wanted sp)).tileGrant)
  putUnlessNull old ([s.base, flags.zext 64, s.size].flatMap Bits.toBytes)

def sigreturn (i : Nat) (u : UserRegs) : M UserRegs := do
  demand (!((← get).task i).hasTiles)
  let v ← restoreSigframe i u
  exitOrDeliver i v (waited := false) (← get)

/-! ## Sending -/

/-- Only a thread that has ended may still be found. -/
def targetExited (x : State) (id : U64) : M Unit := do
  failIf (!((← chance .zombieFound) && x.lastMasks.any (·.1 == id))) ESRCH

/-- The caller is woken for a signal that names it and that it does not block. -/
def postAndReport (i : Nat) (g : SigInfo) : M Unit := do
  let wakes := fun (x : State) =>
    g.target == (x.task i).tid && x.keepsSignal g && !sigismember (x.task i).blocked g.signo
      && !(x.unkillable && unblockable.contains g.signo)
  let x ← postInternal i g
  when (wakes x) (modifyState (setSigpending i))
  when (!x.hasTarget g) (targetExited x g.target)
  failIf (SIGRTMAX <ᵇ g.signo) EINVAL

/-- Number zero sends nothing. If the queue is full, the call fails or the details are lost. -/
def sendSignal (i : Nat) (g : SigInfo) : M Unit := do
  let x ← get
  if !validSigno g.signo then postAndReport i g
  else
    when (x.hasTarget g) drain
    if ← chance .fails then
      notify .queueFull
      failIf (isQueueable g && g.code != some SI_USER) EAGAIN
      postAndReport i { g with code := none, fields := 0#256, queued := none }
    else postAndReport i g

/-- The sender is the real user of thread `i`, if that is known. -/
def State.signed (x : State) (i : Nat) (g : SigInfo) : SigInfo :=
  (((x.task i).attrs.lookup (.realId .user)).getD []).foldr
    (fun id h => { h with fields := h.fields.splice 32 (Bits.ofNat 32 id) }) g

/-- The world delivers to other processes and to groups. -/
def kill (i : Nat) (target : U64) (signo : Signo) (world : M U64) : M U64 := do
  let x ← get
  if target == x.pid || x.hasTid target then
    returnZero (sendSignal i (x.signed i (← selfSigInfo target (shared := true) signo SI_USER)))
  else world

/-- Calls that send to one thread refuse numbers below one. -/
def checkThreadIds (process thread : U64) : M Unit :=
  failIf ([process, thread].any fun id => id == 0#64 || id.bit 31) EINVAL

/-- `tkill` or `tgkill`. The world sends it unless the call names the `own` process. -/
def tkill (i : Nat) (own : State → Bool) (process thread : U64) (signo : Signo) (world : M U64) :
    M U64 := do
  checkThreadIds process thread
  let x ← get
  if own x then returnZero (sendSignal i (x.signed i (← selfSigInfo thread false signo SI_TKILL)))
  else world

def queueCodes : List (Bits 32) :=
  [SI_QUEUE, SI_MESGQ, SI_ASYNCIO, SI_SIGIO, SI_DETHREAD, SI_ASYNCNL]

/-- Codes that a thread may send only to itself. Linux knows positive ones at least up to `last`. -/
def isOwnCode (signo : Signo) (code : Bits 32) : Bool :=
  let last := ([(SIGSYS, 2), (SIGBUS, 5), (SIGFPE, FPE_FLTINV.toNat)].lookup signo).getD 6
  code.toNat ≤ᵇ last || code == SI_TKILL
    || (code == SI_KERNEL && !unblockable.contains signo)

/-- The caller gives the details. The code must be one of those above. -/
def sigqueue (i : Nat) (process thread : U64) (shared : Bool) (signo : Signo) (a : U64)
    (world : M U64) : M U64 := do
  let bytes ← copyFromUser a 48
  let word := fun n => Bits.ofBytes 32 (bytes.drop (4 * n))
  let g : SigInfo :=
    ⟨thread, shared, signo, some (word 2), Bits.ofBytes 256 (bytes.drop 16), some (word 1, word 3)⟩
  let x ← get
  let own := process == x.pid || (shared && x.hasTid process)
  demand (queueCodes.contains (word 2) || isOwnCode signo (word 2))
  when (!shared) (checkThreadIds process thread)
  failIf (isOwnCode signo (word 2) && thread != (x.task i).tid) EPERM
  if own then returnZero (sendSignal i g) else world

/-- The details at `a`, if any, must have one of `queueCodes`. -/
def pidfdSendSignal (a : U64) (world : M U64) : M U64 := do
  when (a != 0#64) do demand (queueCodes.contains (Bits.ofBytes 32 (← pinRead (a + 8#64) 4)))
  world

/-! ## Waiting -/

/-- Wait for a signal. If it is gone, the call starts again. -/
def pause (i : Nat) : M U64 := do
  when (!(← wakesSpuriously i)) (block (·.signalPending i))
  failInterrupted i ERESTARTNOHAND

/-- A signal that the mask lets in is noticed at once. The mask outlasts a call that is cut short,
until its signal is taken. A bad argument may be found before the mask is set. -/
def withTemporaryMask (i : Nat) (set : U64) (c : M U64) : M U64 := do
  let swap := fun (x : State) (t : KernelTask) =>
    let due := (x.nextSignal i (t.blocked &&& ~~~set)).isSome
    { t with blocked := blockable set, savedMask := some t.blocked
             sigpending := due, recounted := due }
  let back := changeMask i fun t =>
    { t.setBlocked (t.savedMask.getD 0#64) with
      savedMask := none, recounted := t.savedMask.any (· != t.blocked) }
  modifyState fun x => changeMask i (swap x) x
  let result ← onFail c fun error =>
    modifyState (if [EINTR, ERESTARTNOHAND].contains error then setSigpending i
      else if [EINVAL, EFAULT].contains error then restoreSavedMask i else back)
  modifyState back
  pure result

/-- A wait under the mask at `set`, unless that is null. Linux reads the time limit first. A bad
pointer to the mask is undefined. -/
def withMaskAt (i : Nat) (limit set size : U64) (wait : M U64) : M U64 := do
  if set == 0#64 then wait
  else
    when (limit != 0#64) (void (peek ⟨limit, 16, .read⟩))
    when (size != 8#64 && limit != 0#64) (void (pinRead limit 16))
    when (size == 8#64) (void (pinRead set 8))
    withTemporaryMask i (← readSigset set size) wait

/-- `pair` is null, or holds the address and the size of the mask. -/
def pselect (i : Nat) (limit pair : U64) (wait : M U64) : M U64 := do
  if pair == 0#64 then wait
  else
    let bytes ← copyFromUser pair 16
    withMaskAt i limit (u64At bytes 0) (u64At bytes 8) wait

/-- Take a signal in `set`, or else wait for those in `awaited`. An earlier wake no longer
ends the wait. -/
def takeWaited (i : Nat) (set awaited : U64) (x : State) : State :=
  let waits := if (x.nextSignal i set).isSome then 0#64 else awaited
  updateTask i (fun t => { t with sigwaitSet := waits, sigpending := false })
    (dequeueSignal i (x.nextWaited i set) x)

/-- Take signals until one is not stale. The last turn is one step. -/
def takeLive (i : Nat) (set awaited : U64) : (left : Nat) → M (Option SigInfo)
  | .zero => do
    let x ← takeAtOnce i (·.nextWaited i set) (takeWaited i set awaited)
    pure ((x.nextSignal i (x.nextWaited i set)).bind x.checked)
  | .succ left => do
    let x ← getModifyState (takeWaited i set awaited)
    match x.nextSignal i (x.nextWaited i set) with
    | none => pure none
    | some g => do
      let info ← checkTimer g
      if info.isSome then pure info else takeLive i set awaited left

/-- Report a signal in `set` that is not stale, or run `otherwise`. -/
def dequeueWaited (i : Nat) (set awaited a : U64) (otherwise : M U64) : M U64 := do
  let turns := (← get).pending.length + 1 + (← choose .retries)
  match ← takeLive i set awaited turns with
  | none => otherwise
  | some g => do
    putUnlessNull a (siginfoBytes g)
    pure (Bits.ofNat 64 g.signo)

/-- The wait may end for no reason, but not every time. -/
def sigtimedwait (i : Nat) (a limit wanted : U64) : M U64 := do
  let set := blockable wanted
  let ready := fun (x : State) => x.signalPending i || (x.nextSignal i set).isSome
  let last := fun (late : Bool) =>
    dequeueWaited i set 0#64 a (fail (if late then EAGAIN else EINTR))
  let early := boundedChance i .rt_sigtimedwait .spuriousWake
  notify (.sigtimedwait set)
  if limit == 0#64 then
    dequeueWaited i set set a do
      when (!(← early)) (block ready)
      last false
  else
    let time ← pinTimespec limit
    if time.all (· == 0#8) then last true
    else dequeueWaited i set set a do
      if ← early then last false else last (← waitWithTimeout ⟨false, false, time⟩ ready)

end X86.User.Linux
