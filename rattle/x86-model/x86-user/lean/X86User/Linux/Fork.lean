-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Mm.Allocator
public import X86User.Linux.Return

/-! `fork`, `vfork` and `clone`. -/

@[expose] public section
namespace X86.User.Linux

structure CloneArgs where
  (flags stack parentTid childTid tls pidfd cgroup : U64)

abbrev CloneArgs.has (c : CloneArgs) (flag : U64) : Bool := Linux.has c.flags flag

/-- The word to clear when the child ends, or zero. -/
abbrev CloneArgs.clearTid (c : CloneArgs) : U64 :=
  if c.has CLONE_CHILD_CLEARTID then c.childTid else 0#64

/-! ## Threads -/

def isThreadClone (flags : U64) : Bool :=
  hasFlags flags (CLONE_VM ||| CLONE_FS ||| CLONE_FILES ||| CLONE_SIGHAND ||| CLONE_THREAD)
    (CLONE_SYSVSEM ||| CLONE_SETTLS ||| CLONE_PARENT_SETTID ||| CLONE_CHILD_SETTID
      ||| CLONE_CHILD_CLEARTID ||| CLONE_DETACHED ||| CLONE_PARENT ||| CLONE_UNTRACED ||| CLONE_IO
      ||| CLONE_PTRACE ||| CSIGNAL)

def State.pidInUse (x : State) (id : U64) : Bool :=
  x.processes.any fun y => y.pid == id || y.tasks.any (·.tid == id)

/-- Linux may still find a thread that is ending. -/
def State.pidKnown (x : State) (id : U64) : Bool :=
  x.pidInUse id || x.processes.any (·.ending.any (·.tid == id))

/-- Fails if the number `id` is in use or the process is dying. The new thread is woken for a
signal only if its creator is. -/
def addTask (i : Nat) (id clearTid : U64) (j : Nat) (x : State) : Option State :=
  let t := x.task i
  let task := { KernelTask.new j id clearTid t.blocked with
    seccomp := t.seccomp, filterAdders := t.filterAdders, attrs := t.attrs }
  if x.pidInUse id || x.ending.any (·.tid == id) || x.dying then none
  else some { x with
    threads := j :: x.threads, tasks := task :: x.tasks
    spuriouslyWoken :=
      if x.signalPending i || x.spuriouslyWoken.contains i then j :: x.spuriouslyWoken
      else x.spuriouslyWoken.filter (· != j) }

def isThreadReply : OrError U64 → Bool
  | .error error => 0 <ᵇ error && error <ᵇ ERESTARTSYS
  | .ok id => isTaskId id

/-- The world gives the number or refuses. In a dying process it need not reply. -/
def askThreadId : M U64 := do
  match ← awaitReply .threadId isThreadReply (·.dying) with
  | none => failAny
  | some a => orFail a

def spawnThread (id : U64) (admit : Nat → State → Option State) (child : UserRegs)
    (hold : Option (State → Bool)) : M Unit := do
  drain
  failIf (!(← request (I := interface)
    (.spawn (.started · id) admit (← clobberOnReturn child) hold))) EAGAIN

/-- As `addTask`, for a thread that waits for `setBorn`. -/
abbrev addUnborn (i : Nat) (id clearTid : U64) (j : Nat) (x : State) : Option State :=
  addTask i id clearTid j { x with unborn := id :: x.unborn }

def setBorn (id : U64) (x : State) : State := { x with unborn := x.unborn.filter (· != id) }

/-- The thread can get signals before its number is stored at `a`, and runs after. -/
def spawnParentSettid (i : Nat) (id : U64) (child : UserRegs) (clearTid a : U64) : M Unit := do
  spawnThread id (addUnborn i id clearTid) child (some (!·.unborn.contains id))
  store32 a (id.slice 0 32)
  drain
  modifyState (setBorn id)

/-- The thread starts in `retFromFork`, where it stores its number at `childTid`. Its creator may
store it at `parentTid`. -/
def spawnChildSettid (i : Nat) (id : U64) (child : UserRegs) (c : CloneArgs) : M Unit := do
  let storing := fun (t : KernelTask) =>
    if t.tid == id then { t with setChildTid := some c.childTid } else t
  drain
  failIf (!(← request (I := interface) (.fork
    { regs := child, inModel := true, copied _ := 0
      admit j _ x := addUnborn i id c.clearTid j x
      notice j _ := .started (j.getD 0) id }))) EAGAIN
  when (c.has CLONE_PARENT_SETTID) (store32 c.parentTid (id.slice 0 32))
  drain
  modifyState fun x => setBorn id { x with tasks := x.tasks.map storing }

/-- The number of the new thread may be stored by the thread itself, by its creator, by both or by
neither. No thread starts if a signal was due. -/
def cloneThread (i : Nat) (child : UserRegs) (c : CloneArgs) : M U64 := do
  let x ← get
  demand (isThreadClone c.flags && c.stack != 0#64 && !x.inVfork)
  let id ← askThreadId
  when (x.pending.any (x.task i).accepts) (failInterrupted i ERESTARTNOINTR)
  if c.has CLONE_CHILD_SETTID then spawnChildSettid i id child c
  else if c.has CLONE_PARENT_SETTID then spawnParentSettid i id child c.clearTid c.parentTid
  else spawnThread id (addTask i id c.clearTid) child none
  pure id

/-! ## Processes -/

/-- Optional for `isForkClone` and `isVforkClone`. -/
def forkOptionFlags : U64 :=
  CSIGNAL ||| CLONE_PIDFD ||| CLONE_SETTLS ||| CLONE_CHILD_CLEARTID ||| CLONE_CLEAR_SIGHAND
    ||| CLONE_FS ||| CLONE_PARENT ||| CLONE_SYSVSEM ||| CLONE_UNTRACED ||| CLONE_IO ||| CLONE_NEWNS
    ||| CLONE_NEWCGROUP ||| CLONE_NEWUTS ||| CLONE_NEWIPC ||| CLONE_NEWUSER ||| CLONE_NEWPID
    ||| CLONE_NEWNET ||| CLONE_PTRACE ||| CLONE_DETACHED ||| CLONE_INTO_CGROUP ||| CLONE_FILES

def isForkClone (flags : U64) : Bool :=
  hasFlags flags 0#64 (forkOptionFlags ||| CLONE_PARENT_SETTID ||| CLONE_CHILD_SETTID)

def isVforkClone (flags : U64) : Bool := hasFlags flags (CLONE_VM ||| CLONE_VFORK) forkOptionFlags

def flushSignalHandlers (actions : Table Signo Sigaction) : Table Signo Sigaction :=
  .ofFn fun signo => .initial ((actions.get signo).handler == SIG_IGN)

/-- For a child that runs as thread `j`. Its `actions` are copied before its memory. It may be woken
for a signal of its parent. -/
def childSignals (flags : U64) (actions : Table Signo Sigaction) (j : Nat) (x : Signals) :
    Signals :=
  { x with
    actions := if has flags CLONE_CLEAR_SIGHAND then flushSignalHandlers actions else actions
    pending := [], timers := .const .once, spuriouslyWoken := [j], picked := none, halting := []
    stopped := false, unkillable := false }

/-- The child of thread `i`, as thread `j`. -/
def childGroup (i : Nat) (id : U64) (c : CloneArgs) (j : Nat) (x : State) : ThreadGroup :=
  let t := x.task i
  let sharesVm := c.has CLONE_VM
  let task := { KernelTask.new j id c.clearTid t.blocked with
    setChildTid := if c.has CLONE_CHILD_SETTID then some c.childTid else none
    altStack := t.altStack, rseq := if sharesVm then 0#64 else t.rseq
    rseqLen := t.rseqLen, rseqSig := t.rseqSig, rseqBytes := t.rseqBytes, seccomp := t.seccomp
    attrs := t.attrs.without (if c.has CLONE_NEWUSER then Attr.creds else []) }
  { x.group with
    pid := id, isRoot := false, threads := [j], tasks := [task], unborn := [id], lastMasks := []
    lastStacks := [], groupExit := none, inVfork := sharesVm, madeBy := t.tid, wakeFirst := []
    ending := [], endsLate := false, firstThread := j, readings := [], openFiles := .empty
    addingFilter := []
    parent := if c.has CLONE_PARENT then x.parent else some x.firstThread }

/-! ## Copying the address space -/

/-- In the child no call is changing a page, so a guard that was changing is `lost`. Wiping removes
a guard. -/
def copyPageState (wipe : Bool) (state : PageState) : PageState :=
  if [PageState.guarding, .unguarding].contains state then .lost
  else if wipe && [PageState.lazyFree, .guard].contains state then .normal
  else state.settled

/-- The child lacks the page, gets an unused frame for it, or has it as it is. No page lies past
`stop`. -/
def copyPage (stop : Nat) (x : MmState) (page : Nat) (m : UserPage) : Option UserPage :=
  let mark := x.forkAdvice.get page
  let state := copyPageState mark.wipeOnFork (if x.borrowed.get page then .lazyFree else m.state)
  if mark.dontFork || stop ≤ᵇ page then none
  else some { m with
    frame := if mark.wipeOnFork then x.nextFrame + page else m.frame, state := state }

/-- The mappings of files that a child gets. -/
def MmState.inheritedFiles (x : MmState) : List FileMap :=
  x.files.filter fun v => v.pages.toList.any fun page =>
    x.stillMaps v page && !(x.forkAdvice.get page).dontFork

/-- The stack of the child starts higher if it lacks the lowest page. It grows into frames above
those for wiped pages. -/
def dupMm (barriers : List Nat) (stop : Nat) (x : MmState) : MmState :=
  liftStack (fun page => (x.pages.get page).isSome) (setAsideFrames
    { noteChange .fork nowhere x with
      nextFrame := x.nextFrame + stop
      pages := .ofFn fun page => (x.pages.get page).bind (copyPage stop x page)
      sealed := .ofFn fun page =>
        x.sealed.get page && ((x.pages.get page).bind (copyPage stop x page)).isSome
      files := x.inheritedFiles, barriers := barriers, locked := .const false, locksNew := false
      remapping := [], expectedFaults := [], borrowed := .const false
      futexQueue := [], waitingOnMany := [], piLocks := [] })

/-- A new space for the child, whose private frames are `shift` above those of its parent. In
another time namespace it cannot go on with a function of the vDSO. -/
def addCopy (child : ProcessState) (barriers : List Nat) (shift : Nat) (x : State) : State :=
  let stopped := if has x.unshared CLONE_NEWTIME then [] else x.interruptedVdso
  let copy := dupMm barriers x.spacePages x.mm
  { x with
    nextFrame := copy.nextFrame + shift
    touched := .ofFn fun frame => x.touched.get (if frame <ᵇ shift then frame else frame - shift)
    otherSpaces := ⟨copy.relocate shift,
      { x.vdsoMap with interruptedVdso := stopped, seeds := [] }, [child]⟩ :: x.otherSpaces }

/-! ## The calls -/

/-- A child in the model needs a free number and a parent that is not dying. It runs once it is
visible, and the parent gets any descriptor for it. -/
def startChild (i : Nat) (flags id : U64) (pidfd : NewFds) (child : ForkChild interface State) :
    M Unit := do
  let admit := fun j shift x => (child.admit j shift x).filter fun _ => !x.pidInUse id && !x.dying
  when (!(← request (.fork { child with admit := admit }))) do
    modifyState (onFds (·.finish i))
    failAny
  modifyState (addChild flags id child.inModel)
  notify (.childVisible id)
  when child.inModel (modifyState (onPid id (setBorn id)))
  modifyState fun x => countBirth id (loseFiles
    ((giveFds i 0 pidfd x).getD
      (onFds (fun t => (pidfd.foldr (fun y u => (u.note y).touch y.1) t).finish i) x)))

/-- The barriers are copied before the pages. The words that the call fills stay pinned, so the
child may find anything in them. -/
def forkCopy (i : Nat) (flags id : U64) (pidfd : NewFds)
    (child : (thread : Nat) → State → ProcessState) (regs : UserRegs) (inModel : Bool) :
    M Unit := do
  let barriers := (← get).barriers
  drain
  startChild i flags id pidfd
    { regs := regs, inModel := inModel, copied := (·.nextFrame)
      admit j shift x := some (addCopy (child j x) barriers shift x)
      notice j x := .forked id j (some (x.inheritedFiles.map (·.number))) }

/-- The caller waits until the child gives the address space back. -/
def forkShare (i : Nat) (flags id : U64) (pidfd : NewFds)
    (child : (thread : Nat) → State → ProcessState) (regs : UserRegs) : M Unit := do
  unpinAndDrain
  startChild i flags id pidfd
    { regs := regs, inModel := true, copied _ := 0
      admit j _ x := some { x with sharers := child j x :: x.sharers }
      notice j _ := .forked id j none }
  block fun x => !x.sharers.any (·.madeBy == (x.task i).tid) || x.dying

/-- The first steps of a child. -/
def retFromFork (i : Nat) (u : UserRegs) : M UserRegs := do
  block fun x => !x.unborn.contains (x.task i).tid
  let t := (← get).task i
  forM (store32 · (t.tid.slice 0 32)) t.setChildTid.toList
  deliverSignal i u

variable (A : Allocator) (scope : Scope) (cause : SyscallArgs)

/-- Linux stores to the word later than the model does, so the stack must have grown to it. -/
def demandReached (used : Bool) (a : U64) : M Unit :=
  when used do demand (!(← get).mayGrowTo (pageOf a))

/-- Linux takes the number of the child and the descriptor for it after the reply, so other threads
may free them first. -/
def askClone (i holds : Nat) (args : List Marshalled) : M SyscallReply :=
  let ends := fun (a : SyscallReply) (x : State) =>
    let pidfd := fdsIn (a.outputs.headD [])
    let fits := pidfd.all (· <ᵇ 2 ^ 31)
      && (x.tasks.length != 1 || (giveFds i 0 (pidfd.map (·, .unknown)) x).isSome)
      && ![1#64, x.pid, (x.task i).tid].contains a.result
      && (x.tasks.length != 1 || !(x.childrenSince i x).any (·.pid == a.result))
    if isErrno a.result then some (onFds (·.finish i) x)
    else if fits then tryOnFds (fun t => (t.call i).map (t.copy i)) x else none
  onTable i .copies holds ends
    (askUninterruptibly .clone (fun id => isErrno id || isTaskId id) args)

/-- The world copies or shares the descriptors and gives the number of the child. A child in the
model must stay in the PID namespace. No one else may write the word for its descriptor. -/
def cloneProcess (i : Nat) (regs : UserRegs) (c : CloneArgs) : M U64 := do
  failIf (c.has CLONE_PIDFD
    && (c.has CLONE_DETACHED || (c.has CLONE_PARENT_SETTID && c.pidfd == c.parentTid))) EINVAL
  demand (isForkClone c.flags || (isVforkClone c.flags && !(← get).inVfork))
  demandReached (c.has CLONE_PIDFD) c.pidfd
  let room ← marshalArg [] (.outEvenOnError 4, if c.has CLONE_PIDFD then c.pidfd else 0#64)
  forM pinBuffer (outputs [room])
  let old ← getModifyState (expose i)
  let table := old.fds
  let alone := old.tasks.length == 1
  drain
  let group := if c.has CLONE_INTO_CGROUP then [.value c.cgroup] else []
  let a ← askClone i (if c.has CLONE_PIDFD then 1 else 0) (.value c.flags :: room :: group)
  let id ← ofWord a.result
  modifyState fun x => { loseFiles x with fds := x.fds.filter fun _ => !c.has CLONE_FILES }
  let apart := has (c.flags ||| (← get).unshared) CLONE_NEWPID
  demand (!(apart && (c.has CLONE_VM || scope.children regs)))
  demandReached (c.has CLONE_PARENT_SETTID) c.parentTid
  when (c.has CLONE_PARENT_SETTID) (copyOut c.parentTid (id.slice 0 32).toBytes)
  let signals := childSignals c.flags (← get).actions
  let fds := fun (x : State) =>
    let files := FdFiles.of (.ofFn (x.since i table).fdInfo) x.fdTop
    if c.has CLONE_FILES then none else (ownFds (onFds (fun t => .of (t.forChild i) files) x)).fds
  let child := fun j (x : State) =>
    ⟨signals j x.signals, { childGroup i id c j x with fds := fds x }⟩
  let file := if alone then ⟨some .pidfd, some O_RDWR, some true⟩ else FdInfo.unknown
  let pidfd := (fdsIn (a.outputs.headD [])).map (·, file)
  if c.has CLONE_VM then forkShare i c.flags id pidfd child regs
  else forkCopy i c.flags id pidfd child regs (scope.children regs)
  pure id

/-- The child gets the shapes of the tiles without their data. -/
def clone (i : Nat) (u : UserRegs) (c : CloneArgs) : M U64 := do
  let fs := if c.has CLONE_SETTLS then { u.fs with base := c.tls } else u.fs
  let sp := if c.stack == 0#64 then u.gpr.get .rsp else c.stack
  let child := { u with
    gpr := (u.gpr.set .rax 0#64).set .rsp sp, fs := fs
    tiles := .withConfig .initial u.tiles.config }
  demandUserAddress fs.base
  if !c.has CLONE_THREAD then cloneProcess scope i child c else cloneThread i child c

/-- A failure to start a thread or process shows in the trace, as does a late restart. -/
def cloneLike (i : Nat) (flags : U64) (c : M U64) : M U64 := do
  let start := do
    mayStart A cause flags
    c
  mayBeInterrupted i unpick ERESTARTNOINTR
  onFail start fun _ => notify (.refused cause.call)

/-- The arguments are up to eleven words in memory, and those for chosen numbers must be zero. Linux
first tests that any later bytes are zero, so a longer buffer must not fault. -/
def clone3 (i : Nat) (u : UserRegs) (a size : U64) : M U64 := do
  failIf (size.toNat <ᵇ CLONE_ARGS_SIZE_VER0) EINVAL
  failIf (pageBytes <ᵇ size.toNat) E2BIG
  when (CLONE_ARGS_SIZE_VER2 <ᵇ size.toNat) (void (pinRead a size.toNat))
  let bytes ← copyFromUser a size.toNat
  let word := fun n => u64At bytes (8 * n)
  let flags := word 0
  let exitSignal := word 4
  let stack := word 5
  let stackSize := word 6
  let cgroup := word 10
  failIf ((bytes.drop CLONE_ARGS_SIZE_VER2).any (· != 0#8)) E2BIG
  demand (word 8 ||| word 9 == 0#64 && !has flags CLONE_NEWTIME)
  failIf (has flags (CLONE_DETACHED ||| CSIGNAL) || SIGRTMAX <ᵇ exitSignal.toNat
    || (has flags (CLONE_THREAD ||| CLONE_PARENT) && exitSignal != 0#64)
    || (has flags CLONE_INTO_CGROUP
      && (2 ^ 31 ≤ᵇ cgroup.toNat || size.toNat <ᵇ CLONE_ARGS_SIZE_VER2))
    || (stack == 0#64) != (stackSize == 0#64)) EINVAL
  demand (stack.toNat + stackSize.toNat ≤ᵇ (← get).userEnd)
  unpinReads
  cloneLike A cause i flags (clone scope i u
    { flags := flags ||| exitSignal, stack := stack + stackSize
      parentTid := word 3, childTid := word 2, tls := word 7, pidfd := word 1, cgroup := cgroup })

end X86.User.Linux
