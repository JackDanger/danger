-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Exit
public import X86User.Linux.Rseq
public import X86User.Linux.Signal.Frame
public import X86User.Machine.Entry

/-! The way back to user code: a call gets its result or starts again, signals are taken, and the
thread resumes or ends. -/

@[expose] public section
namespace X86.User.Linux

def clobberOnReturn (u : UserRegs) : M UserRegs := do pure (clobber u (← anyBits 896))

/-- Return to user code. -/
def returnLive (i : Nat) (u : UserRegs) (x : State) : M UserRegs := do
  refreshRseq i x
  clobberOnReturn u

/-- The thread ends if the process is dying. Otherwise the result is the state. -/
def unlessGroupExit (i : Nat) : M State := do
  let x ← get
  match x.groupExit with
  | none => pure x
  | some status => exitThread i status

def exitToUser (i : Nat) (u : UserRegs) : M UserRegs := do returnLive i u (← unlessGroupExit i)

/-- Return without taking what is due, and name a thread that was woken for it. -/
def exitLeaving (i : Nat) (u : UserRegs) : M UserRegs := do
  let x ← unlessGroupExit i
  forM (nameWoken i x) (x.pending.filter fun g => g.processDirected && (x.recipients g).contains i)
  returnLive i u x

/-! ## Taking signals -/

/-- The signals to take now: none if the thread is to end. Without `takeAll`, those that stop or are
ignored stay pending. -/
def State.deliverable (x : State) (i : Nat) (takeAll : Bool) : U64 :=
  let idle := fun signo => [Disposition.ignore, .stop].contains (x.effectiveDisposition signo)
  if x.dying then 0#64
  else if takeAll then x.unblocked i
  else x.unblocked i &&& ~~~sigset ((x.pending.map (·.signo)).filter idle)

/-- A handler may be for one use. -/
def spendHandler (g : SigInfo) (x : State) : State :=
  if x.disposition g.signo == .handle && has (x.actions.get g.signo).flags SA_RESETHAND then
    setHandler g.signo SIG_DFL x
  else x

/-- Join a stop if `takeAll`, or take the next signal. Taking STOP stops the process at once. -/
def dequeueForDelivery (i : Nat) (takeAll : Bool) (x : State) : State :=
  let set := x.deliverable i takeAll
  let next := x.nextSignal i set
  let untimed := next.filter (timerOf · == none)
  let taken := untimed.toList.foldr spendHandler (dequeueSignal i set x)
  let halts := next.any (x.effectiveDisposition ·.signo == .stop)
  let stops := next.any (·.signo == SIGSTOP)
  let join := fun (y : State) => { y with halting := i :: y.halting, stopped := y.stopped || stops }
  if takeAll && x.stopped then join x else if halts then join taken else taken

/-- The state that gives the action for a signal taken in `x`. For a timer Linux reads the action
later. -/
def lookUpAction (g : SigInfo) (x : State) : M State :=
  if (timerOf g).isSome then getModifyState (spendHandler g) else pure x

/-- The thread has taken a signal that stops. Nothing stops if CONT has emptied `halting` meanwhile.
Only STOP stops an orphaned group. -/
def stopProcess (i : Nat) (signo : Signo) : M Unit := do
  let holds := !(← chance .orphaned) || signo == SIGSTOP
  modifyState fun x => { x with
    halting := x.halting.filter (· != i), stopped := x.stopped || (holds && x.halting.contains i) }

/-- Wait for the next CONT. Linux may still have to update the `rseq` area. -/
def waitWhileStopped (i : Nat) : M Unit := do
  let x ← get
  request (.unpin (!disjointFrom (x.task i).rseq rseqAreaBytes ·))
  refreshRseq i x
  drain
  notify .halted
  block fun x => x.dying || !x.halting.contains i

/-- A lost frame brings SEGV. If it was for SEGV, that handler is dropped. -/
def loseFrame (i : Nat) (signo : Signo) (u : UserRegs) : M UserRegs := do
  modifyState fun x =>
    forceSignal i SIGSEGV SI_KERNEL 0#256
      (if signo == SIGSEGV then setHandler SIGSEGV SIG_DFL x else x)
  pure u

def startHandler (i : Nat) (a : Sigaction) (g : SigInfo) (trap : Overlay) (u : UserRegs) :
    M UserRegs := do
  drain
  let x ← get
  refreshRseq i x
  let room ← findsRoom i a (u.gpr.get .rsp)
  let frame := [x.sigframeRoom i a (u.gpr.get .rsp)]
  let v ← (if room then fillingFreed x.mm frame (fun _ => frame) (setupSigframe i a g trap u)
    else loseFrame i g.signo u)
  refreshRseq i x
  pure v

/-- This also clears the marks of having been woken. -/
def restoreSavedMask (i : Nat) (x : State) : State :=
  changeMask i (fun t =>
    { t with blocked := t.savedMask.getD t.blocked, savedMask := none
             sigpending := false, recounted := false, settled := true })
    { x with spuriouslyWoken := x.spuriouslyWoken.filter (· != i) }

def restoreMaskAndReturn (i : Nat) (u : UserRegs) : M UserRegs := do
  modifyState (restoreSavedMask i)
  exitToUser i u

/-- If the mask changes or a signal has come for this thread, `more` takes what is due. -/
def restoreMaskThen (i : Nat) (u : UserRegs) (more : M UserRegs) : M UserRegs := do
  let x ← getModifyState (restoreSavedMask i)
  if (x.task i).savedMask.any (· != (x.task i).blocked) || x.mustDeliver i then
    refreshRseq i x
    more
  else exitLeaving i u

/-- A thread that may have been woken for nothing may leave what other threads can take. -/
def leavesSignals (i : Nat) (x : State) : M Bool :=
  if x.spuriouslyWoken.contains i && !x.mustDeliver i then chance .signalStolen else pure false

/-- Signals that came after the thread took one may be left, unless the handler changes the mask. -/
def leavesAfterTaking (i : Nat) (mask : U64) : M Bool := do
  let x ← get
  if (x.task i).blocked == mask && (x.nextSignal i (x.unblocked i)).isSome && !x.mustDeliver i then
    chance .signalStolen
  else pure false

/-- The registers to go on with, given the first handler. -/
abbrev Resume := Option Sigaction → UserRegs

/-- Each turn takes a signal or, only if `takeAll`, waits out a stop. Later frames pile up on the
first. `after` runs when the turns are used up. -/
def deliverLoop (i : Nat) (trap : Overlay) (takeAll : Bool) (after : Resume → M UserRegs)
    (regs : Resume) : (left : Nat) → M UserRegs
  | .zero => after regs
  | .succ left => do
    void (unlessGroupExit i)
    let loop := fun r => deliverLoop i trap takeAll after r left
    let take := dequeueForDelivery i takeAll
    let x ← (if takeAll then getModifyState take else takeAtOnce i (·.deliverable i false) take)
    if takeAll && x.stopped then
      waitWhileStopped i
      loop regs
    else
      match x.nextSignal i (x.deliverable i takeAll) with
      | none => restoreMaskThen i (regs none) (loop fun _ => regs none)
      | some g => do
        match ← (if takeAll then checkTimer g else pure (x.checked g)) with
        | none => loop regs
        | some info => do
          let y ← lookUpAction g x
          match y.effectiveDisposition g.signo with
          | .ignore => loop regs
          | .stop => do
            stopProcess i g.signo
            loop regs
          | .kill => exitGroup i (.killed g.signo)
          | .handle => do
            let a := y.actions.get g.signo
            demand (!(y.task i).hasTiles)
            let u ← startHandler i a info trap (regs (some a))
            let more := loop fun _ => u
            if ← leavesAfterTaking i (y.task i).blocked then restoreMaskThen i u more else more

/-- Turns enough for what is pending: each signal may bring SEGV or a stop. -/
def State.deliveryFuel (x : State) : Nat := 2 * x.pending.length + 2

/-- More signals may come. If they use up the turns, the thread gets last turns, enough for what is
then pending. -/
def deliver (i : Nat) (trap : Overlay) (regs : Resume) : M UserRegs := do
  let last := fun rest => do
    deliverLoop i trap (takeAll := false) (fun r => restoreMaskAndReturn i (r none)) rest
      (← get).deliveryFuel
  deliverLoop i trap (takeAll := true) last regs ((← get).deliveryFuel + (← choose .retries))

def deliverSignal (i : Nat) (u : UserRegs) : M UserRegs := deliver i [] fun _ => u

def deliverOrLeave (i : Nat) (x : State) (regs : Resume) : M UserRegs := do
  if (← leavesSignals i x) && !(x.task i).recounted then
    restoreMaskThen i (regs none) (deliverSignal i (regs none))
  else deliver i [] regs

/-! ## After a call -/

def setRestart (i : Nat) (r : Restart) : State → State :=
  updateTask i fun t => { t with restartBlock := r }

/-- Step back over SYSCALL (two bytes), to repeat the call or to make `restart_syscall`. -/
def rewindSyscall (u : UserRegs) (code : Errno) : UserRegs :=
  let timed := Bits.ofNat 64 Sysno.restart_syscall.number
  let number := if code == ERESTART_RESTARTBLOCK then timed else u.gpr.get .rax
  { u with rip := u.rip - 2#64, gpr := u.gpr.set .rax number }

/-- The results that ask to repeat any call. -/
abbrev asksToRepeat (code : Errno) : Bool :=
  [ERESTARTSYS, ERESTARTNOINTR, ERESTARTNOHAND].contains code

/-- The waits that `restart_syscall` repeats. -/
def timedWait (u : UserRegs) : Bool :=
  Sysno.among [.poll, .nanosleep, .futex, .clock_nanosleep] (callNumber u)

/-- A call that was cut short starts again, or fails with EINTR if `code` and the first handler say
so. -/
def handleRestart (i : Nat) (u : UserRegs) (code : Errno) : M UserRegs := do
  let again := rewindSyscall u code
  let fails := fun (a : Sigaction) =>
    code != ERESTARTNOINTR && !(code == ERESTARTSYS && has a.flags SA_RESTART)
  let keep := setRestart i (.again (u.gpr.get .rax) (syscallArgs u))
  let x ← getModifyState fun y => if code == ERESTART_RESTARTBLOCK then keep y else y
  deliverOrLeave i x fun handler =>
    if handler.any fails then { u with gpr := u.gpr.set .rax (negErrno EINTR) } else again

/-- Take a due signal, or return. A thread that was woken may leave it to others if it `waited`.
A thread that returns is no longer `spuriouslyWoken`. -/
def exitOrDeliver (i : Nat) (u : UserRegs) (waited : Bool) (x : State) : M UserRegs :=
  if (x.task i).sigpending && waited then deliverOrLeave i x fun _ => u
  else if (x.task i).sigpending || x.mustDeliver i then deliverSignal i u
  else if x.spuriouslyWoken.contains i then restoreMaskThen i u (deliverSignal i u)
  else if x.signalPending i then exitLeaving i u
  else exitToUser i u

/-- Whether a thread that lives on finds a cause to look for signals. -/
def looksForSignals (i : Nat) : M Bool := do
  let x ← get
  if !x.dying && (x.signalPending i || x.spuriouslyWoken.contains i) then
    return !(← chance .signalUnnoticed)
  else pure false

/-- The call starts again or gets its result. A signal may come after Linux has looked for signals,
during work left for the way back. Linux then updates the `rseq` area first. -/
def syscallReturn (i : Nat) (u : UserRegs) (result : U64) : M UserRegs := do
  let x ← get
  let code := errnoOf result
  let restarts := asksToRepeat code || (code == ERESTART_RESTARTBLOCK && timedWait u)
  let waited := !Sysno.among [.kill, .rt_sigqueueinfo, .rt_sigprocmask] (callNumber u)
  if (x.task i).sigpending && restarts then handleRestart i u code
  else
    refreshRseq i x
    exitOrDeliver i { u with gpr := u.gpr.set .rax result } waited x

/-- After `rseq`, Linux fills a new area before or after it takes the signals that it finds. -/
def rseqReturn (i : Nat) (u : UserRegs) (result : U64) : M UserRegs := do
  let x ← get
  let t := x.task i
  let fill := when (result == 0#64 && t.rseq != 0#64) (updateRseqCpu i x t.rseq t.rseqLen)
  let late ← chance .notMigrated
  when (!late) fill
  when (← looksForSignals i) (modifyState (setSigpending i))
  let v ← syscallReturn i u result
  when late fill
  pure v

end X86.User.Linux
