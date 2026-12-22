-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Return
public import X86User.Linux.Execve.Loaded

/-! `execve`. -/

@[expose] public section
namespace X86.User.Linux

/-- An aligned pointer is one load, so others may change it between reads. -/
def readPointer (a : U64) (k : Nat) : M U64 := do
  let copy := if a.field 0 3 == 0 then readNow else pinRead
  pure (u64At (← copy (a + Bits.ofNat 64 (8 * k)) 8) 0)

def countPointers (a : U64) (seen : Nat) : (left : Nat) → M Nat
  | .zero => pure seen
  | .succ left => do
    match (← readPointer a seen) == 0#64 with
    | true => pure seen
    | false => countPointers a (seen + 1) left

/-- The number of pointers before a null one, cut at a number that Linux refuses. -/
def countArgv (a : U64) : M Nat :=
  if a == 0#64 then pure 0 else countPointers a 0 (MAX_ARG_STRINGS + 1)

/-- Linux reads the first `count` pointers again, from the last, each followed by its string, which
is cut at a length that Linux refuses. -/
def pinStrings (a : U64) (later : List (List Byte)) : (count : Nat) → M (List (List Byte))
  | .zero => pure later
  | .succ k => do pinStrings a ((← pinString (← readPointer a k) [] MAX_ARG_STRLEN) :: later) k

/-- The decimal digits of a number that has at most this many. -/
def decimal (n : Nat) : (places : Nat) → List Byte
  | .zero => []
  | .succ places =>
    (if n <ᵇ 10 then [] else decimal (n / 10) places) ++ [Bits.ofNat 8 (48 + n % 10)]

/-- "/dev/fd/" -/
def devFd : List Byte := [slash, 0x64#8, 0x65#8, 0x76#8, slash, 0x66#8, 0x64#8, slash]

/-- The name that Linux gives the file. `more` is empty for `execve`, and for `execveat` starts with
a descriptor of 32 bits, which has up to ten digits. -/
def execPath (name : List Byte) : (more : List U64) → List Byte
  | [] => name
  | dirfd :: _ =>
    if dirfd == AT_FDCWD || name.head? == some slash then name
    else devFd ++ decimal dirfd.toNat 10 ++ if name.isEmpty then [] else slash :: name

/-- Unless loading fails, a sole thread hands on no descriptor that is surely closed or marked
close-on-exec, but perhaps one for the file. -/
def State.handsOn (x : State) : OrError Executable → Bool
  | .error number => validErrno number
  | .ok y =>
    let stays := fun n => (x.fdState n != .free && (x.fdInfo n).cloexec != some true)
      || y.auxv.contains (AT_EXECFD, Bits.ofNat 64 n)
    x.tasks.length != 1 || y.fails || y.descriptors.all stays

/-- The real user and group stay. -/
def fitsIds (old : Attrs) : OrError Executable → Bool
  | .error _ => true
  | .ok y => old.afterExec.agree (.inAuxv y.auxv)

/-- A signal may cut the call. -/
def sendExec (i : Nat) (path : List Byte) (args env : List (List Byte)) (more : List U64)
    (valid : OrError Executable → Bool) : M (Option (OrError Executable)) := do
  let x ← getModifyState (expose i)
  let fits := fun a => valid a && x.handsOn a && fitsIds (x.task i).attrs a
  match ← askWorld (.execve path args env more false) fits (·.signalPending i) with
  | some a => pure (some a)
  | none => do
    modifyState (setSigpending i)
    askWorld (.execve path args env more true) fits (·.dying)

def askExec (i : Nat) (path : List Byte) (args env : List (List Byte)) (more : List U64)
    (fits : OrError Executable → Bool) : M Executable := do
  let a ← failOrSend (.execve path args env more false) isFailure
    (sendExec i path args env more fits)
  orFail (a.getD (.error EINTR))

def State.inExec (x : State) : Bool := x.groupExit.any (·.nextProgram.isSome)

/-- Linux knows the signals of POSIX timers by their code alone. -/
def withoutTimers (pending : List SigInfo) : List SigInfo :=
  pending.filter (·.code != some SI_TIMER)

/-- Once alone, the caller takes the number of the process. -/
def becomeLeader (i : Nat) (x : State) : State :=
  let pending := x.pending.map fun g => { g with target := x.pid }
  if x.inExec && x.tasks.length == 1 then
    updateTask i (fun t => { t with tid := x.pid }) { x with pending := pending, lastMasks := [] }
  else x

/-- How thread `i` launches the next program. In secure mode the limit on the stack is capped. -/
def State.nextLaunch (x : State) (i : Nat) (g : NextProgram) : Launch :=
  let capped := g.auxv.contains (AT_SECURE, 1#64) && Bits.ult STK_LIM x.stack.limit
  let ignores := fun signo => (x.actions.get signo).handler == SIG_IGN
  { path := g.path, args := g.args, env := g.env
    stackLimit := if capped then STK_LIM else x.stack.limit, auxv := g.auxv
    blocked := g.blocked, seccomp := (x.task i).seccomp, interpreter := .ofList g.interpreter
    ignored := sigset ((List.range' 1 SIGRTMAX).filter ignores), fixedLayout := g.fixedLayout
    descriptors := g.descriptors, lowestFds := x.lowestFds
    fdLimit := x.fdLimit.map (Bits.ofNat 64), refusals := x.refusals, keepsIds := x.keepsIds }

/-- The loaded state `new` takes the place of the current process, in unused frames. It keeps the
number, a kill, and the pending signals except those of POSIX timers. A stop under way is lost, and
the thread may have been woken for a signal that is gone. -/
def stateAfterExec (i : Nat) (new x : State) : State :=
  pruneCache { new with
    frames := { x.frames with nextFrame := x.nextFrame + new.nextFrame }
    vm := new.relocate x.nextFrame
    pid := x.pid, isRoot := x.isRoot, groupExit := x.groupExit.filter (·.nextProgram.isNone)
    threads := x.threads
    tasks := new.tasks.map fun t =>
      { t with thread := i, tid := x.pid, attrs := t.attrs.over (x.task i).attrs.afterExec }
    pending := (x.pending.filter (timerOf · == none)).map fun g => { g with target := x.pid }
    spuriouslyWoken := [i], unkillable := x.unkillable, unshared := x.unshared
    firstThread := x.firstThread, parent := x.parent, family := x.family
    otherSpaces := x.spacesLeft, rootStatus := x.rootStatus }

/-- The last thread of a process gets a program, which is loaded as the first one is. -/
def Loads (x : State) (i : Nat) (g : NextProgram) (y : NewImage State) : Prop :=
  x.threads = [i] ∧
  ∃ s : UserMachine interface State, Loaded s x.boot (.ofList g.file) (x.nextLaunch i g) ∧
    s.threads.get 0 = .ready y.regs ∧
    y = ⟨stateAfterExec i s.kernel x, y.regs, x.nextFrame, s.kernel.nextFrame, s.mem.contents⟩

/-! ## What the next program gets -/

/-- The path is not too long, and empty only if a flag allows that. -/
def namesFile (name : List Byte) (more : List U64) : Bool :=
  name.length <ᵇ PATH_MAX
    && (!name.isEmpty || has (more.getD 1 0#64) (Bits.ofNat 64 AT_EMPTY_PATH))

/-- The program gets the arguments `passed`. For a script or `binfmt_misc`, two or more take the
place of the first. -/
def Launch.gets (l : Launch) (passed : List (List Byte)) : Bool :=
  l.args == passed
    || (passed.length <ᵇ l.args.length && !l.args.any (·.contains 0#8)
      && l.args.drop (l.args.length + 1 - passed.length) == passed.drop 1)

/-- The strings fit, before and after Linux adds arguments, with pointers to those `passed`. -/
def Launch.hasRoomFor (l : Launch) (passed : List (List Byte)) : Bool :=
  (passed ++ l.env).all (·.length <ᵇ MAX_ARG_STRLEN)
    && max l.strings { l with args := passed }.strings + 8 * (passed ++ l.env).length
      ≤ᵇ { l with auxv := [] }.argRoom

/-- It has the entries that C libraries read, and fits beside those of the loader. -/
def Launch.usualAuxv (l : Launch) : Bool :=
  let keys := l.auxv.map (·.1)
  [AT_MINSIGSTKSZ, AT_HWCAP, AT_HWCAP2, AT_UID, AT_EUID, AT_GID, AT_EGID, AT_SECURE].all
      keys.contains
    && !keys.any loaderAuxKeys.contains && keys.length <ᵇ auxvEntries
    && l.auxv.contains (AT_CLKTCK, 100#64) && l.minSigstackFits 512
    && l.auxv.all fun y => y.1 != AT_SECURE || y.2.toNat ≤ᵇ 1

/-- No arguments count as one empty string. Secure mode caps the stack only later. -/
def fitsExec (x : State) (i : Nat) (args : List (List Byte)) (next : Executable → NextProgram) :
    OrError Executable → Bool
  | .error error => validErrno error
  | .ok y =>
    let l := { x.nextLaunch i (next y) with stackLimit := x.stack.limit }
    let passed := if args.isEmpty then [[]] else args
    l.gets passed && l.hasRoomFor passed && l.usualAuxv

/-! ## Starting it -/

variable (scope : Scope)

/-- Once the other threads have ended, the next program starts or the process leaves the model. -/
def finishExec (i : Nat) (g : NextProgram) : M UserRegs := do
  block fun x => x.threads == [i] || (!scope.programs g && x.isRoot && x.alone)
  let x ← get
  if scope.programs g && x.inExec then
    demand (loadable (.ofList g.file) (x.nextLaunch i g))
    request (I := interface) (.exec g .execDone)
  else .exit (.thread (processEnd i (.replaced g)))

/-- The other threads end, and the caller takes the number of the process unless it is killed
first. The signals of POSIX timers go before it lets go of its memory, or `later`. A failure
kills. -/
def beginNewExec (i : Nat) (g : NextProgram) (fails : Bool) : M UserRegs := do
  let x ← getModifyState fun y => if y.dying then y else setGroupExit (.replaced g) y
  failIf x.dying EAGAIN
  unpinAndDrain
  failIf (!(← getModifyState (becomeLeader i)).inExec) EAGAIN
  let dropTimers := modifyState fun y => { y with pending := withoutTimers y.pending }
  let later ← chance .timersLinger
  when (!later) dropTimers
  releaseThreadMemory { x.task i with tid := x.pid } (dying := true)
  when fails (modifyState (setGroupExit (.killed SIGSEGV)))
  syncFiles
  when later dropTimers
  finishExec scope i g

/-- Linux reads the path first, by words of 8 bytes, if it finds memory for it. -/
def loadNext (i : Nat) (path argv envp : U64) (more : List U64) : M UserRegs := do
  when ((← getMm).mustFault .read path) do
    mayFail (fail ENOMEM)
    failIfFaults ⟨path, 8, .read⟩
  let name ← pinString path [] PATH_MAX
  let argc ← countArgv argv
  let env ← pinStrings envp [] (← countArgv envp)
  let args ← pinStrings argv [] argc
  let next := fun (y : Executable) => NextProgram.mk (execPath name more) y.file y.interpreter
    y.auxv y.args env 0#64 y.fixedLayout y.descriptors
  let x ← get
  let fits := if namesFile name more then fitsExec x i args next else isFailure
  let y ← askExec i name args env more fits
  beginNewExec scope i { next y with blocked := ((← get).task i).blocked } y.fails

/-- The new program starts, or the old one gets the error. -/
def execReturn (i : Nat) (u : UserRegs) (c : M UserRegs) : M UserRegs := do
  match ← c.attempt with
  | .error error => syscallReturn i u (negErrno error)
  | .ok start => deliverSignal i start

def execve (i : Nat) (u : UserRegs) : M UserRegs :=
  execReturn i u (loadNext scope i (u.gpr.get .rdi) (u.gpr.get .rsi) (u.gpr.get .rdx) [])

def execveat (i : Nat) (u : UserRegs) : M UserRegs := do
  demand (!has (u.gpr.get .r8) AT_EXECVE_CHECK)
  execReturn i u (loadNext scope i (u.gpr.get .rsi) (u.gpr.get .rdx) (u.gpr.get .r10)
    ([Gpr.rdi, .r8].map fun g => Param.int.truncate (u.gpr.get g)))

end X86.User.Linux
