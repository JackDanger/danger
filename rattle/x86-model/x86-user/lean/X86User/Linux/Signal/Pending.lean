-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Abi.Wait
public import X86User.Linux.Monad

/-! Signals on their way: which are kept, who may take them, and in what order. -/

@[expose] public section
namespace X86.User.Linux

/-- Signal `n` is bit `n - 1` of a set. -/
def sigset (signos : List Signo) : U64 := Bits.ofFlags 64 (signos.map (· - 1, true))

def sigismember (set : U64) (signo : Signo) : Bool := set.bit (signo - 1)

abbrev unblockable : List Signo := [SIGKILL, SIGSTOP]

def blockable (set : U64) : U64 := set &&& ~~~sigset unblockable

def KernelTask.setBlocked (t : KernelTask) (set : U64) : KernelTask :=
  { t with blocked := blockable set, sigpending := t.sigpending || blockable set != t.blocked }

def stopSignals : List Signo := [SIGSTOP, SIGTSTP, SIGTTIN, SIGTTOU]

inductive Disposition
  | ignore | stop | kill | handle
  deriving DecidableEq

def State.disposition (x : State) (signo : Signo) : Disposition :=
  let handler := (x.actions.get signo).handler
  if handler == SIG_IGN then .ignore
  else if handler != SIG_DFL then .handle
  else if [SIGCHLD, SIGCONT, SIGURG, SIGWINCH].contains signo then .ignore
  else if stopSignals.contains signo then .stop else .kill

/-- The effect when the signal is sent or taken. Process 1 ignores default actions, but for KILL and
STOP. -/
def State.effectiveDisposition (x : State) (signo : Signo) : Disposition :=
  let spared := x.unkillable && x.disposition signo != .handle && !unblockable.contains signo
  if spared then .ignore else x.disposition signo

def setHandler (signo : Signo) (handler : U64) (x : State) : State :=
  { x with actions := x.actions.set signo { x.actions.get signo with handler := handler } }

/-- The number of the timer that sent it. -/
def timerOf (g : SigInfo) : Option (Bits 32) :=
  if g.code == some SI_TIMER && g.queued.isNone then some (g.fields.slice 0 32) else none

/-- The 128 bytes that describe it (`siginfo_t`). -/
def siginfoBytes (g : SigInfo) : List Byte :=
  let words := g.queued.getD (0#32, 0#32)
  (Bits.zext 1024
    (g.fields ++ words.2 ++ g.code.getD SI_USER ++ words.1 ++ Bits.ofNat 32 g.signo)).toBytes

def State.hasTid (x : State) (id : U64) : Bool := x.tasks.any (·.tid == id)

/-- One of its threads has made a process that is not yet born. -/
def State.forking (x : State) : Bool :=
  x.processes.any fun y => x.hasTid y.madeBy && y.unborn.contains y.pid

abbrev State.hasTarget (x : State) (g : SigInfo) : Bool := g.processDirected || x.hasTid g.target

def isFor (id : U64) (g : SigInfo) : Bool := g.processDirected || g.target == id

/-- Both are for the process, or for the same thread. -/
def sameQueue (g other : SigInfo) : Bool :=
  g.processDirected == other.processDirected && isFor g.target other

abbrev KernelTask.accepts (t : KernelTask) (g : SigInfo) : Bool :=
  isFor t.tid g && !sigismember t.blocked g.signo

/-- Real-time signals with details, and those of timers. Others are kept once. -/
def isQueueable (g : SigInfo) : Bool :=
  (SIGRTMIN ≤ᵇ g.signo && g.code.isSome) || (timerOf g).isSome

/-- An ignored signal is kept only if the thread it names blocks it or is not there. -/
def State.keepsSignal (x : State) (g : SigInfo) : Bool :=
  let named := x.tasks.find? (·.tid == g.target)
  let repeats := x.pending.any fun other => sameQueue g other && other.signo == g.signo
  validSigno g.signo && (g.processDirected || named.isSome)
    && (x.effectiveDisposition g.signo != .ignore || named.all (sigismember ·.blocked g.signo))
    && (isQueueable g || !repeats)

def State.unblocked (x : State) (i : Nat) : U64 := ~~~(x.task i).blocked

/-! ## Who is woken

A signal for the process may be `picked` for the thread that it names. Others then need not see
it. -/

/-- The signal was picked for another thread, and this one has no cause to look for it. -/
def State.hides (x : State) (t : KernelTask) (g : SigInfo) : Bool :=
  x.picked == some g && t.tid != g.target && t.settled && !x.spuriouslyWoken.contains t.thread

def State.recipients (x : State) (g : SigInfo) : List Nat :=
  (x.tasks.filter fun t => t.accepts g && !x.hides t g).map (·.thread)

/-- The thread has cause to look: it is to end or stop, was marked, or sees a signal that it does
not block. -/
def State.signalPending (x : State) (i : Nat) : Bool :=
  let t := x.task i
  x.dying || x.stopped || t.sigpending
    || x.pending.any fun g => isFor t.tid g && sigismember (x.unblocked i) g.signo && !x.hides t g

/-- It does not block the signal, or waits for it. -/
def KernelTask.canTake (t : KernelTask) (g : SigInfo) : Bool :=
  sigismember (~~~t.blocked ||| t.sigwaitSet) g.signo

/-- A stop is due, or a signal that woke the thread or that no other can take. -/
def State.mustDeliver (x : State) (i : Nat) : Bool :=
  let others := x.tasks.filter (·.thread != i)
  x.stopped || x.pending.any fun g => isFor (x.task i).tid g && sigismember (x.unblocked i) g.signo
    && ((x.picked == some g && g.target == (x.task i).tid) || x.wokenFor.contains (g.signo, i)
      || !(g.processDirected && others.any (·.canTake g)))

/-- Keep the wakes for signals that are pending in `old`. -/
def forgetWoken (old x : State) : State :=
  { x with wokenFor := x.wokenFor.filter fun y =>
      old.pending.any fun g => g.processDirected && g.signo == y.1 }

/-- If no thread of `old` was woken or waits for it, a new signal wakes only the thread that it
names, if that one neither blocks it nor waits for others. Otherwise a pick with that number
ends. -/
def pick (g : SigInfo) (old x : State) : State :=
  let quiet := old.tasks.all fun t =>
    !old.signalPending t.thread && !old.spuriouslyWoken.contains t.thread
      && !sigismember t.sigwaitSet g.signo
  let wanted := old.tasks.any fun t =>
    t.tid == g.target && !sigismember t.blocked g.signo && t.sigwaitSet == 0#64
  let y := forgetWoken old x
  if !g.processDirected || (!old.keepsSignal g && g.signo <ᵇ SIGRTMIN) then x
  else if quiet && wanted then { y with picked := some g }
  else { y with picked := x.picked.filter (·.signo != g.signo) }

/-- Any thread may now be woken. -/
def unpick (x : State) : State := { x with picked := none }

/-- A change of mask ends the pick. -/
def changeMask (i : Nat) (f : KernelTask → KernelTask) (x : State) : State :=
  unpick (updateTask i f x)

/-- Some thread that can take the signal, such as `i`, was woken for it. Choice zero is the usual
one. -/
def nameWoken (i : Nat) (x : State) (g : SigInfo) : M Unit := do
  let able := x.tasks.filter fun t => t.canTake g && !x.hides t g
  let takers := (able.filter (·.tid == g.target) ++ able.reverse).map (·.thread)
  let woken := (g.signo, takers.getD (← choose (.upTo (takers.length - 1))) i)
  modifyState fun y => { y with wokenFor := woken :: y.wokenFor.filter (· != woken) }

/-! ## Sending -/

def flushSignals (signos : List Signo) (x : State) : State :=
  let gone := signos.flatMap fun signo => x.pending.filter (·.signo == signo)
  { x with
    pending := x.pending.filter (!signos.contains ·.signo)
    spuriouslyWoken := gone.flatMap x.recipients ++ x.spuriouslyWoken }

def queueSignal (g : SigInfo) (x : State) : State :=
  let same := fun (other : SigInfo) => isQueueable g && x.keepsSignal g && other.code.isNone
    && sameQueue g other && other.signo == g.signo
  if x.pending.any same then
    { x with pending := x.pending.map fun other => if same other then g else other }
  else if x.keepsSignal g then { x with pending := x.pending ++ [g] } else x

def setTimer (timer : Bits 32) (state : TimerState) (x : State) : State :=
  { x with timers := x.timers.set timer state }

/-- What a thread gets of a signal that it has taken. The count of overruns follows the number of
the timer. -/
def State.checked (x : State) (g : SigInfo) : Option SigInfo :=
  match ((timerOf g).map x.timers.get).getD .once with
  | .stale => none
  | .once => some g
  | .repeats overrun => some { g with fields := g.fields.splice 32 overrun }

/-- Linux checks the timer after it has taken the signal. -/
def checkTimer (g : SigInfo) : M (Option SigInfo) :=
  if (timerOf g).isSome then do pure ((← get).checked g) else pure (some g)

/-- A signal without details is judged as if `kill` had sent it. -/
def State.isFatal (x : State) (g : SigInfo) : Bool :=
  x.keepsSignal { g with code := g.code.or (some SI_USER) } && x.disposition g.signo == .kill
    && x.tasks.any (·.accepts g)

def endStop (x : State) : State :=
  { x with
    halting := [], stopped := false
    spuriouslyWoken := if x.stopped then x.tasks.map (·.thread) else x.spuriouslyWoken }

/-- Stopping and continuing cancel each other, perhaps even if sent to a thread that has ended. A
signal that kills stays pending. One for the process may name such a thread, whose last mask then
counts if it is known. -/
def postSignal (g : SigInfo) (atOnce : Bool) (x : State) : State :=
  let resumes := if stopSignals.contains g.signo then [SIGCONT] else []
  let cancelled := if g.signo == SIGCONT then stopSignals else resumes
  let found := x.hasTarget g || (atOnce && x.lastMasks.any (·.1 == g.target))
  let cleared := flushSignals (cancelled.filter fun _ => found)
    (if g.signo == SIGCONT && found then endStop x else x)
  let mask := (x.lastMasks.lookup g.target).getD none
  let unblocked := (mask.map (!sigismember · g.signo)).getD atOnce
  if x.isFatal g && (atOnce || g.signo == SIGKILL) then
    setGroupExit (.killed g.signo) (queueSignal g x)
  else if g.processDirected && !x.hasTid g.target && x.effectiveDisposition g.signo == .ignore
      && unblocked then cleared
  else queueSignal g cleared

/-- These dump core, so they wait for a thread to take them. -/
def dumpsCore (signo : Signo) : Bool :=
  [SIGQUIT, SIGILL, SIGTRAP, SIGABRT, SIGBUS, SIGFPE, SIGSEGV, SIGXCPU, SIGXFSZ, SIGSYS].contains
    signo

def State.dumping (x : State) : Bool :=
  match x.groupExit with
  | some (.killed signo) => dumpsCore signo
  | _ => false

/-- KILL may replace the status while the process dumps core, so the old one is dropped. -/
def killDuringDump (g : SigInfo) (atOnce : Bool) (x : State) : State :=
  if g.signo == SIGKILL && atOnce && x.dumping && x.isFatal g then { x with groupExit := none }
  else x

/-- A fault that is blocked or ignored gets the default action. -/
def forceInfo (i : Nat) (signo : Signo) (code : Bits 32) (detail : Bits 256)
    (more : Option (Bits 32 × Bits 32)) (x : State) : State :=
  let t := x.task i
  let g : SigInfo := ⟨t.tid, false, signo, some code, detail, more⟩
  let bared := { x with unkillable := false }
  if sigismember t.blocked signo || x.disposition signo == .ignore then
    queueSignal g (updateTask i (·.setBlocked (t.blocked &&& ~~~sigset [signo]))
      (setHandler signo SIG_DFL bared))
  else queueSignal g (if x.disposition signo == .handle then x else bared)

def forceSignal (i : Nat) (signo : Signo) (code : Bits 32) (detail : Bits 256) : State → State :=
  forceInfo i signo code detail none

/-- If the signal kills, it does so as it arrives: a thread that has nothing else to take is ready
for it, and none waits for it. -/
def State.fatalOnArrival (x : State) (g : SigInfo) : Bool :=
  let waits :=
    fun (t : KernelTask) => isFor t.tid g && sigismember (t.blocked &&& t.sigwaitSet) g.signo
  let ready :=
    fun j => !x.signalPending j && !x.spuriouslyWoken.contains j && (x.task j).sigwaitSet == 0#64
  x.disposition g.signo == .kill && !x.unkillable && !x.tasks.any waits
    && ((unpick x).recipients g).any ready

/-- KILL or STOP that process 1 ignores. STOP still cancels a pending CONT. -/
def ignoreForInit (g : SigInfo) : State → State :=
  flushSignals (if g.signo == SIGSTOP then [SIGCONT] else [])

/-- It is dying, other than for `execve`. -/
def State.exiting (x : State) : Bool := x.groupExit.any (·.nextProgram.isNone)

/-- The signal reaches the process. `now` says that it takes effect as it is sent, and `atOnce` that
KILL ends a core dump, and that a process that is still exiting drops the signal. -/
abbrev arrive (g : SigInfo) (atOnce now : Bool) (x : State) : State :=
  let y := killDuringDump g atOnce x
  if atOnce && y.exiting then x else pick g x (postSignal g now y)

/-- The process has asked not to be told when a child stops or continues. -/
def State.declines (x : State) (g : SigInfo) : Bool :=
  g.signo == SIGCHLD && g.code.any [CLD_TRAPPED, CLD_STOPPED, CLD_CONTINUED].contains
    && has (x.actions.get SIGCHLD).flags SA_NOCLDSTOP

/-- The world sends a signal. Nothing comes if the process `declines` it or its timer's signal is
still pending. Process 1 may ignore STOP. -/
def postExternal (g : SigInfo) (atOnce : Bool) (x : State) : State :=
  if x.declines g || ((timerOf g).isSome && x.pending.any (timerOf · == timerOf g)) then x
  else if x.unkillable && g.signo == SIGSTOP && x.hasTarget g && !atOnce then ignoreForInit g x
  else arrive g atOnce ((atOnce || x.fatalOnArrival g) && !(dumpsCore g.signo && x.isFatal g)) x

/-- From this process, with any user number. -/
def selfSigInfo (target : U64) (shared : Bool) (signo : Signo) (code : Bits 32) : M SigInfo := do
  let sender := (← get).pid.splice 32 (← choose .uid)
  pure ⟨target, shared, signo, some code, sender.zext 256, none⟩

/-- If signal `g` from thread `i` kills and dumps no core, it does so as it is sent: the sender can
take it and, if it is for the process, no thread waits for it. -/
def State.fatalAtOnce (x : State) (i : Nat) (g : SigInfo) : Bool :=
  (x.task i).accepts g
    && (!g.processDirected || (x.disposition g.signo == .kill && !x.unkillable
      && !x.tasks.any (sigismember ·.sigwaitSet g.signo)))

/-- Thread `i` sends a signal. The result is the old state. -/
def postInternal (i : Nat) (g : SigInfo) : M State := do
  let atOnce ← chance (.immediate g)
  getModifyState fun x =>
    if unblockable.contains g.signo && x.unkillable && x.hasTarget g && !x.exiting then
      ignoreForInit g x
    else arrive g atOnce
      ((atOnce || x.fatalAtOnce i g || x.fatalOnArrival g) && !dumpsCore g.signo) x

/-- A thread brings a signal on itself, or on its process by `pidfd_send_signal` or by `kill` of a
group or ended thread. -/
def raiseOnSelf (i : Nat) (killed : Option U64) (signo : Signo) : M Unit := do
  let x ← get
  let named := killed.map fun (a : U64) => if a == 0#64 || a.bit 31 then x.pid else a
  void (postInternal i (← selfSigInfo (named.getD (x.task i).tid) killed.isSome signo SI_USER))

/-! ## Taking -/

/-- A thread's own signals come first. Among them faults with a positive code come first, then
signals with the number of a fault, then the rest by number. -/
def dequeueRank (g : SigInfo) : Nat :=
  let fault := [SIGILL, SIGTRAP, SIGBUS, SIGFPE, SIGSEGV, SIGSYS].contains g.signo
  (if g.processDirected then 200 else 0)
    + if !fault then 100 + g.signo
      else if !g.processDirected && g.code.any (Bits.slt 0#32) then 0 else g.signo

def State.nextSignal (x : State) (i : Nat) (set : U64) : Option SigInfo :=
  let offered := x.pending.filter fun g => isFor (x.task i).tid g && sigismember set g.signo
  offered.find? fun g => offered.all (dequeueRank g ≤ᵇ dequeueRank ·)

/-- The thread counts as woken for all that is pending for the process. -/
def dequeueSignal (i : Nat) (set : U64) (x : State) : State :=
  let next := x.nextSignal i set
  let woken := next.toList.flatMap x.recipients
  let seen := (x.pending.filter (·.processDirected)).map (·.signo, i)
  { x with
    pending := x.pending.eraseP (next == some ·), picked := none
    spuriouslyWoken := woken ++ x.spuriouslyWoken.filter (!woken.contains ·)
    wokenFor := seen ++ x.wokenFor.filter (!seen.contains ·) }

/-- Take stale signals until the next one is not. -/
def dropStale (i : Nat) (set : State → U64) (x : State) : State :=
  let step := fun (y : State) (_ : SigInfo) =>
    if (y.nextSignal i (set y)).any (y.checked · == none) then dequeueSignal i (set y) y else y
  x.pending.foldl step x

/-- Drop and `take` in one step. The result is the state before `take`. -/
def takeAtOnce (i : Nat) (set : State → U64) (take : State → State) : M State := do
  pure (dropStale i set (← getModifyState fun x => take (dropStale i set x)))

/-- The signal that a wait takes, as a set. Unlike in delivery, codes do not affect the order. -/
def State.nextWaited (x : State) (i : Nat) (set : U64) : U64 :=
  let bare := { x with pending := x.pending.map fun (g : SigInfo) => { g with code := none } }
  sigset ((bare.nextSignal i set).toList.map (·.signo))

/-! ## Calls that are cut short -/

def setSigpending (i : Nat) : State → State := updateTask i fun t => { t with sigpending := true }

def failInterrupted {α : Type} (i : Nat) (code : Errno) : M α := do
  modifyState (setSigpending i)
  fail code

/-- A call may be cut short when a signal is due in the state that it `sees`. `clone` sees none as
picked for another thread. -/
def mayBeInterrupted (i : Nat) (sees : State → State) (code : Errno) : M Unit := do
  when ((sees (← get)).signalPending i) do
    when (!(← chance .signalUnnoticed)) (failInterrupted i code)

end X86.User.Linux
