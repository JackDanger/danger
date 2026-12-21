-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Children
public import X86User.Linux.External.Marshal

/-! `wait4` and `waitid`. The world replies, as Linux could. -/

@[expose] public section
namespace X86.User.Linux

/-! ## Requests -/

/-- The children that a wait is for. -/
inductive WaitTarget
  | all
  | process (id : U64)
  /-- Zero is the group of the caller. -/
  | group (id : U64)
  /-- The process behind a descriptor, which is not known here. -/
  | pidfd
  deriving DecidableEq

structure WaitCall where
  call : Sysno
  target : WaitTarget
  options : U64
  (output usage : Arg)
  /-- The error for bad arguments. -/
  refused : Option Errno

/-- As a 32-bit number, -1 is any child, and other negative ones name a group. -/
def WaitTarget.ofWait4 (id : U64) : WaitTarget :=
  if id == 0xFFFFFFFF#64 then .all
  else if id.bit 31 then .group (0x100000000#64 - id)
  else if id == 0#64 then .group id else .process id

def WaitTarget.ofWaitid (kind : Nat) (id : U64) : WaitTarget :=
  if kind == P_ALL then .all
  else if kind == P_PID then .process id
  else if kind == P_PGID then .group id else .pidfd

def WaitTarget.mayFind (id : U64) : WaitTarget → Bool
  | .process named => named == id
  | _ => true

def waitOptions : U64 := WNOHANG ||| WUNTRACED ||| WCONTINUED ||| WNOTHREAD ||| WALL ||| WCLONE

def wait4Error (id options : U64) : Option Errno :=
  if !hasFlags options 0#64 waitOptions then some EINVAL
  else if id == 0x80000000#64 then some ESRCH else none

def waitidError (kind : Nat) (id options : U64) : Option Errno :=
  if hasFlags options 0#64 (waitOptions ||| WEXITED ||| WNOWAIT)
    && has options (WEXITED ||| WUNTRACED ||| WCONTINUED) && kind ≤ᵇ P_PIDFD
    && (kind == P_ALL || !id.bit 31) && (kind != P_PID || id != 0#64) then none
  else some EINVAL

def WaitCall.ofRequest : Request → Option WaitCall
  | .syscall .wait4 [.value id, room, .value options, usage] _ =>
    some ⟨.wait4, .ofWait4 id, options ||| WEXITED, room, usage, wait4Error id options⟩
  | .syscall .waitid [.value kind, .value id, room, .value options, usage] _ =>
    some ⟨.waitid, .ofWaitid kind.toNat id, options, room, usage, waitidError kind.toNat id options⟩
  | _ => none

/-! ## Replies -/

inductive ChildEvent
  | exited (code : Nat)
  | killed (signo : Signo) (dumped : Bool)
  | stopped
  /-- A stop that is, or may be, for a tracer. -/
  | trapped
  | continued

def ChildEvent.ofStatus (word : Nat) : ChildEvent :=
  if word == 0xFFFF then .continued
  else if word % 256 == 0x7F then .trapped
  else if word % 256 == 0 then .exited (word / 256)
  else if word <ᵇ 128 then .killed word false else .killed (word - 128) true

def ChildEvent.ofCode (code : Bits 32) (status : Nat) : Option ChildEvent :=
  [(CLD_EXITED, .exited status), (CLD_KILLED, .killed status false),
    (CLD_DUMPED, .killed status true), (CLD_TRAPPED, .trapped), (CLD_STOPPED, .stopped),
    (CLD_CONTINUED, .continued)].lookup code

def ChildEvent.fits (options : U64) : ChildEvent → Bool
  | .exited code => has options WEXITED && code <ᵇ 256
  | .killed signo dumped => has options WEXITED && validSigno signo && (!dumped || dumpsCore signo)
  | .stopped => has options WUNTRACED
  | .trapped => true
  | .continued => has options WCONTINUED

inductive WaitOutcome
  | nothing
  | found (child : U64) (event : Option ChildEvent)
  /-- The reply does not show whether or which. -/
  | hidden

def Arg.isOutput : Arg → Bool
  | .output _ => true
  | _ => false

/-- A buffer is full, or there is none. -/
def Arg.filledBy (bytes : List Byte) : Arg → Bool
  | .output size => bytes.length == size
  | arg => arg != .fault

/-- The results of a call that finds nothing. -/
def WaitCall.idleResults (w : WaitCall) : List U64 :=
  let byFd := fun error => if w.target == .pidfd then [negErrno error] else []
  negErrno (w.refused.getD ECHILD) :: byFd EBADF
    ++ if has w.options WNOHANG then [0#64] else negErrno ERESTARTSYS :: byFd EAGAIN

/-- `wait4` stores a status only if it finds a child. -/
def WaitCall.readStatus (w : WaitCall) (result : U64) (told : List Byte) : Option WaitOutcome :=
  if w.idleResults.contains result then admitIf (·.isEmpty) told .nothing
  else admitIf (w.output.filledBy ·) told (.found result ((fdsIn told).head?.map .ofStatus))

/-- The signal, error, code, child, user and status, with a gap after the third. -/
def waitidFields (bytes : List Byte) : List Nat := (fdsIn bytes).eraseIdx 3

/-- `waitid` stores zeros if it finds no child. -/
def WaitCall.readInfo (w : WaitCall) (result : U64) (told : List Byte) : Option WaitOutcome :=
  let field := fun k => (waitidFields told).getD k 0
  if !w.output.filledBy told then none
  else if result == 0#64 && told.isEmpty then some .hidden
  else if (waitidFields told).all (· == 0) then admitIf w.idleResults.contains result .nothing
  else if result == 0#64 && field 0 == SIGCHLD && field 1 == 0 then
    (ChildEvent.ofCode (Bits.ofNat 32 (field 2)) (field 5)).map fun event =>
      .found (Bits.ofNat 64 (field 3)) (some event)
  else none

/-- The use of resources comes whole with a child that is found. -/
def WaitCall.allows (w : WaitCall) (used : List Byte) : WaitOutcome → Bool
  | .nothing => used.isEmpty
  | .found child event =>
    w.usage.filledBy used && isTaskId child && w.target.mayFind child
      && event.all (·.fits w.options)
  | .hidden => w.usage.filledBy used || (has w.options WNOHANG && used.isEmpty)

/-- None if Linux gives no such reply. -/
def WaitCall.outcome (w : WaitCall) (mayFault : Bool) (a : SyscallReply) : Option WaitOutcome :=
  let told := if w.output.isOutput then a.outputs.headD [] else []
  let used := if w.usage.isOutput then a.outputs.getLast?.getD [] else []
  if a.result == negErrno EFAULT then
    admitIf (mayFault || [w.output, w.usage].contains ·) .fault .hidden
  else if w.refused.any (a.result != negErrno ·) then none
  else
    (if w.call == .wait4 then w.readStatus a.result told else w.readInfo a.result told).filter
      (w.allows used)

/-! ## The calls -/

def waitAsked : KernelReq interface State → Option WaitCall
  | .receive q _ _ => WaitCall.ofRequest q
  | _ => none

def ChildEvent.isEnd : ChildEvent → Bool
  | .exited _ | .killed _ _ => true
  | _ => false

/-- The call surely has this child to wait for. -/
def WaitCall.covers (w : WaitCall) (c : KnownChild) : Bool :=
  has w.options WEXITED && !has w.options WNOTHREAD && (has w.options WALL || !has w.options WCLONE)
    && (w.target == .all || w.target == .process c.pid)

def WaitCall.mayCollect (w : WaitCall) (c : KnownChild) : WaitOutcome → Bool
  | .nothing => false
  | .found child event => !has w.options WNOWAIT && c.pid == child && event.all (·.isEnd)
  | .hidden => !has w.options WNOWAIT && w.target.mayFind c.pid

/-- A program outside the model ends in any way. -/
def ExitStatus.shownBy : ExitStatus → ChildEvent → Bool
  | .exited code, .exited shown => code.toNat == shown
  | .killed signo, .killed shown _ => signo == shown
  | .replaced _, _ => true
  | _, _ => false

/-- An end is reported after it, and as it was. The model has no tracing, so stops must be asked
for. -/
def WaitCall.agrees (w : WaitCall) (c : KnownChild) : WaitOutcome → Bool
  | .found child none => c.pid != child || !c.inModel || has w.options (WUNTRACED ||| WCONTINUED)
  | .found child (some event) =>
    c.pid != child
      || if event.isEnd then !c.inModel && c.status.all (·.shownBy event)
        else has w.options (WUNTRACED ||| WCONTINUED)
          || (!c.inModel && c.status.all (·.nextProgram.isSome))
  | _ => true

def onWaiters (f : List Nat → List Nat) (x : State) : State :=
  { x with family := { x.family with waiters := f x.family.waiters } }

def endWait (i : Nat) (mayFault : Bool) (start : State) (a : SyscallReply) (x : State)
    (w : WaitCall) : Option State :=
  let known := x.childrenSince i start
  if a.result == negErrno ECHILD && known.any w.covers then none
  else
    ((w.outcome mayFault a).filter fun y => known.all (w.agrees · y)).map fun y =>
      onWaiters (·.filter (· != i)) (forgetChildren (fun c => !c.inModel && w.mayCollect c y) x)

/-- EFAULT may also come if `far`, or as the stack may fail to grow to a buffer. -/
def waitFor (i : Nat) (far : Bool) (buffers : List U64) (world : M U64) : M U64 := do
  let start ← getModifyState fun x => onWaiters (i :: ·) (expose i x)
  let mayFault := far || buffers.any fun a => start.mayGrowTo (pageOf a)
  world.interpret fun q => onReply (fun a x => (waitAsked q).bind (endWait i mayFault start a x)) q

/-- Linux may test all 128 bytes for a user address. -/
def waitid (i : Nat) (info usage : U64) (world : M U64) : M U64 := do
  waitFor i (!(← get).isUserAddress (info + 127#64)) [info, usage] world

end X86.User.Linux
