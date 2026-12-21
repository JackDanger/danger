-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Abi.Commands
public import X86User.Linux.Attr
public import X86User.Linux.Interface
public import X86User.Machine.KernelProg

/-! What Linux keeps: frames, address spaces, and the processes that use each. -/

@[expose] public section
namespace X86.User.Linux

/-- What a futex wait or wake names. -/
structure FutexKey where
  address : U64
  isPrivate : Bool
  mask : Bits 32

/-- A lock that inherits priorities, while threads are queued for it. -/
structure PiLock where
  key : FutexKey
  /-- As Linux counts it. It has not taken the lock while it is still waiting. None once it has
  ended. -/
  owner : Option Nat
  /-- Those that wait, oldest first, and those that are queued but no longer wait. -/
  (waiting leaving : List Nat)

structure Sigaction where
  (handler flags restorer mask : U64)

/-- What a new program starts with. -/
abbrev Sigaction.initial (ignored : Bool) : Sigaction :=
  ⟨if ignored then SIG_IGN else SIG_DFL, 0#64, 0#64, 0#64⟩

/-- A stack for handlers (`sigaltstack`). -/
structure AltStack where
  base : U64
  flags : Bits 32
  size : U64

def AltStack.disabled : AltStack := ⟨0#64, SS_DISABLE, 0#64⟩

/-- What `restart_syscall` does. -/
inductive Restart
  /-- Nothing is claimed. -/
  | unknown
  /-- It fails with EINTR, as after `rt_sigreturn`. -/
  | interrupted
  /-- It repeats this call, once. The registers must still hold `args`. -/
  | again (number : U64) (args : List U64)

inductive SeccompAction
  | errno (code : Errno)
  /-- SIGSYS, with this error number in its details. -/
  | trap (code : Bits 16)
  /-- The thread ends with the signal as its status. -/
  | killThread (signo : Signo)
  | killProcess
  /-- Nothing is claimed. -/
  | other
  deriving DecidableEq

/-- What happens in place of a call that is turned down before it starts, as by `seccomp`. -/
abbrev SeccompFilter := (number : Nat) → (args : List U64) → Option SeccompAction

def SeccompFilter.allowAll : SeccompFilter := fun _ _ => none

/-- What Linux keeps for a thread, starting with its index in the model and its number in the
kernel. -/
structure KernelTask where
  thread : Nat
  tid : U64
  /-- The word that gets its number before it first runs. -/
  setChildTid : Option U64
  /-- The word to clear when the thread ends, or zero. -/
  clearChildTid : U64
  /-- The head of the list of robust locks, or zero. -/
  robustList : U64
  /-- The area for restartable sequences, or zero. -/
  rseq : U64
  /-- The length and signature given with `rseq`. -/
  (rseqLen rseqSig : Bits 32)
  /-- What a long area held when Linux last updated it. -/
  rseqBytes : List Byte
  /-- Sets of signals: those held back, and those that `sigtimedwait` is waiting for. -/
  (blocked sigwaitSet : U64)
  /-- The set to block again after a call that waits under another. -/
  savedMask : Option U64
  altStack : AltStack
  /-- It has tried to use AMX tile data, with permission. -/
  hasTiles : Bool
  /-- It was woken or its mask changed, so it acts as if a signal were due until it has looked. -/
  sigpending : Bool
  /-- A call that waits under another mask let a signal in or changed the mask back, so
  `deliverOrLeave` delivers. -/
  recounted : Bool
  /-- It has looked for signals since it started. -/
  settled : Bool
  /-- With other threads about, it has made a call that the end of the process may cut or wait for.
  Only `execve` clears this. -/
  exposed : Bool
  restartBlock : Restart
  /-- How often in a row a `boundedChance` may still come, by call. -/
  retries : List (Sysno × Nat)
  attrs : Attrs
  seccomp : SeccompFilter
  /-- The threads that added to it since the program or process started, oldest first. -/
  filterAdders : List Nat

def KernelTask.new (thread : Nat) (tid clearChildTid blocked : U64) : KernelTask :=
  { thread := thread, tid := tid, setChildTid := none, clearChildTid := clearChildTid
    robustList := 0#64, rseq := 0#64, rseqLen := 0#32, rseqSig := 0#32, rseqBytes := []
    blocked := blocked, sigwaitSet := 0#64, savedMask := none, altStack := .disabled
    sigpending := false, recounted := false, settled := false, exposed := false
    hasTiles := false, restartBlock := .unknown, retries := [], attrs := []
    seccomp := .allowAll, filterAdders := [] }

/-- Bytes at an address that stand for registers. -/
structure SavedRegs where
  address : U64
  bytes : List Byte
  regs : UserRegs

/-! ## Descriptors -/

/-- What is known of an open descriptor. `access` is as `accessOf` gives it. -/
structure FdInfo where
  kind : Option FileKind
  access : Option Nat
  cloexec : Option Bool

def FdInfo.unknown : FdInfo := ⟨none, none, none⟩

abbrev NewFds := List (Nat × FdInfo)

/-- What is known of the file and mark at each number. -/
structure FdFiles where
  /-- It holds while the number is live and `steady`. -/
  info : Table Nat FdInfo
  /-- How many calls have given or marked the number. -/
  (gives marks : Table Nat Nat)
  /-- No number from here on is live. -/
  top : Nat

def FdFiles.of (info : Table Nat FdInfo) (top : Nat) : FdFiles := ⟨info, .const 0, .const 0, top⟩

/-- `live` is open unless a call under way closes it, `free` unused unless one holds it. -/
inductive FdState
  | live | free | unknown
  deriving DecidableEq

abbrev FdSlots := Table Nat FdState

/-- What a call does. New numbers come as the result (`returns`) or in a buffer (`fills`). `clone`
`copies` until its reply, and then has the slots of the child. -/
inductive FdWork
  | returns | fills | copies
  | replaces (number : Nat)
  | closes (first count : Nat)
  /-- It changes what `execve` closes. -/
  | marks (first count : Nat)
  | copied (child : FdSlots)

/-- A call between its request and its reply. -/
structure FdCall where
  thread : Nat
  work : FdWork
  /-- How many numbers it may have taken that do not show yet. -/
  holds : Nat
  /-- The most that other calls may have held at one time since the request. -/
  othersHeld : Nat
  /-- The slots at the request, but free ones used since are unknown, and a copy loses more
  (`doubt`). A call that closes starts from all free. -/
  seen : FdSlots
  /-- How often others may have closed or replaced what it installed there. -/
  overtaken : Table Nat Nat

structure FdTable where
  slots : FdSlots
  calls : List FdCall
  /-- Live numbers given again beside a close, oldest first, each with the threads that were closing
  it. -/
  reused : List (Nat × List Nat)
  files : FdFiles

def FdTable.of (slots : FdSlots) (files : FdFiles) : FdTable := ⟨slots, [], [], files⟩

/-- A read under way, perhaps of a `signalfd`, with the table at its start and the signals taken. -/
structure Reading where
  (thread fd : Nat)
  table : Option FdTable
  /-- How many records fit, if the reply shows them. -/
  room : Option Nat
  taken : List SigInfo

/-- Calls that change something: how many began, and got a reply. -/
structure CallCount where
  (begun done : Nat)

def CallCount.none : CallCount := ⟨0, 0⟩

def CallCount.begin (c : CallCount) (n : Nat) : CallCount := { c with begun := c.begun + n }

def CallCount.finish (c : CallCount) (n : Nat) : CallCount := { c with done := c.done + n }

/-- None was under way, and only `own` calls have begun since. -/
def CallCount.calmUntil (c later : CallCount) (own : Nat) : Bool :=
  c.begun == c.done && later.begun == c.begun + own

/-- An entry of an `epoll` list. If known, `turn` is the `gives` of the number when it was added,
and `file` an index in `OpenFiles.files`. A wait under way may still report one that is `gone`. -/
structure Watch where
  number : Nat
  (turn file : Option Nat)
  (events data : Nat)
  /-- The thread whose call is adding it. -/
  adder : Option Nat
  gone : Bool
  deriving DecidableEq

/-- What is followed by kind: nothing, the offset of a `memfd`, the count of an `eventfd`, or an
`epoll` list. -/
inductive FileBody
  | stream
  | offset (position : Option Nat)
  | count (value : Option Nat) (semaphore : Bool)
  /-- With the calls that change the entries for a number, and those that wait. -/
  | watches (list : List Watch) (changes : Table Nat CallCount) (waits : CallCount)

/-- What descriptors share after `dup`. -/
structure OpenFile where
  /-- The flags that `F_SETFL` sets. -/
  flags : Option Nat
  body : FileBody
  /-- Calls that set the flags, and those that may change the offset or count. -/
  (flagSets moves : CallCount)
  /-- It may outlive its first number. -/
  copied : Bool
  /-- Others may hold it, so nothing of it is sure. -/
  shared : Bool

structure OpenFiles where
  /-- The index of the file last put at a number, if the process made or opened it. -/
  names : Table Nat (Option Nat)
  /-- By index. None once it is surely closed, or lost. -/
  files : Table Nat (Option OpenFile)
  /-- The next index. -/
  made : Nat
  /-- How often all files were lost: others may have got them, or calls raced on a number. -/
  losses : Nat
  /-- Threads with the numbers that their calls look up. -/
  users : List (Nat × Nat)

def OpenFiles.empty : OpenFiles := ⟨.const none, .const none, 0, 0, []⟩

def OpenFiles.lose (o : OpenFiles) : OpenFiles :=
  { o with files := .const none, losses := o.losses + 1 }

/-! ## Pages -/

/-- Consecutive page numbers. -/
structure PageRange where
  (first count : Nat)

/-- Consecutive frame numbers. -/
abbrev FrameRange := PageRange

/-- Pages that were mapped to a file from its page `offset` on, which was read into the frames from
`frame` on. -/
structure FileMap where
  number : Nat
  file : U64
  pages : PageRange
  (offset frame : Nat)
  shared : Bool
  /-- It was made by `shmat`. -/
  segment : Bool
  /-- No page was ever writable, nor, if it is private, covered by a writable shared mapping. -/
  neverWritable : Bool

/-- A page that is not `normal` is not promised, whatever its rights. The states say for how long.
`unpromised`, `lingers` and `pageFault` say what an access finds. -/
inductive PageState
  | normal
  /-- While a call maps it, or reads it again. -/
  | inTransition
  /-- While a call discards it. The old frame lingers. -/
  | discarding (old : Nat)
  /-- While a call installs a guard. If the call starts again, it is `lost`. -/
  | guarding
  /-- While a call removes a guard. -/
  | unguarding
  /-- Until it is written or dropped. Loads may find its bytes. -/
  | lazyFree
  /-- Until the guard is removed. -/
  | guard
  /-- Until a call or an act gives it another state. -/
  | lost
  /-- Until its file grows. A copy is then `lost`. -/
  | pastEnd
  /-- For all but the vDSO, since Linux may clear it at any time. -/
  | droppable
  deriving DecidableEq

structure UserPage where
  frame : Nat
  (readable writable executable : Bool)
  state : PageState

def UserPage.lingers (m : UserPage) : Option Nat :=
  match m.state with
  | .lazyFree => if m.readable && !m.executable then some m.frame else none
  | .discarding old => if m.readable then some old else none
  | _ => none

def UserPage.promised (m : UserPage) : Mapping :=
  let usable := m.state == .normal
  ⟨m.frame, usable && m.readable, usable && m.writable, usable && m.executable, m.lingers⟩

/-- By page number. -/
abbrev PageMap := Table Nat (Option UserPage)

abbrev PageMap.space (pages : PageMap) : AddressSpace :=
  .ofFn fun page => (pages.get page).map (·.promised)

/-! ## Address spaces -/

structure SyscallArgs where
  call : Sysno
  args : List U64

/-- What the allocator is asked. -/
inductive AllocRequest
  /-- Map `new`, or as many pages elsewhere in `room` if there is one. The pages `moved` are
  carried over, and those `removed` are unmapped. -/
  | map (cause : SyscallArgs) (moved removed new : PageRange) (room : Option PageRange)
  | unmap (cause : SyscallArgs) (pages : PageRange)
  /-- Change or inspect mapped pages. -/
  | modify (cause : SyscallArgs) (pages : PageRange)
  /-- Extend the main stack. -/
  | growStack (gained : PageRange)
  /-- Back the pages that were never used. -/
  | faultIn (used : PageRange)
  /-- Start a thread or process, as the flags of `clone` say. -/
  | thread (cause : SyscallArgs) (flags : U64)

/-- A child lacks the page, or finds zeros in it. -/
structure ForkAdvice where
  (dontFork wipeOnFork : Bool)

/-- The stack of the main thread, which grows on demand (`Linux/Mm/Stack`). -/
structure MainStack where
  /-- Its lowest page, unless a call removed that. It has none below. -/
  low : Nat
  /-- The first page above it. -/
  top : Nat
  /-- The lowest page at which a call may have split it. -/
  seam : Nat
  /-- Frames set aside for pages that it gains, the newest first, or given to discarded pages. -/
  frames : List FrameRange
  /-- Linux looks for room down from the first of these pages, then up from the second. -/
  (mmapBase legacyBase : Nat)
  /-- The soft limit (`RLIMIT_STACK`), in bytes. -/
  limit : U64

/-- It is surely one mapping. -/
def MainStack.whole (s : MainStack) : Bool := s.top ≤ᵇ s.seam

def MainStack.limitPages (s : MainStack) : Nat := s.limit.toNat / pageBytes

/-- The library that Linux maps into a process. -/
structure Vdso where
  /-- Less than `KERNEL_IMAGE_SIZE`. -/
  size : Bits 30
  byte : Nat → Byte
  /-- The offsets of the functions that may be called, with the calls they stand for. -/
  entries : List (Nat × Sysno)
  /-- It may lie above the stack, as before Linux 6.9. -/
  aboveStack : Bool

def Vdso.image (v : Vdso) : File := ⟨v.size.toNat, v.byte⟩

/-- What Linux keeps of its `Host`. -/
structure Boot extends settings : Settings where
  la57 : Bool
  vdsoFile : Option Vdso
  /-- The components that XSAVE stores, or zero if it is off. -/
  xfeatures : U64
  fsgsbase : Bool

/-- What all address spaces share. -/
structure Frames where
  /-- Frames from here on are unused and hold zeros. -/
  nextFrame : Nat
  /-- The frames shared with files. -/
  shared : Table Nat Bool
  /-- The shared mappings that added a page of a file that is still mapped, newest first. -/
  pageCache : List FileMap
  /-- Frames used since the start, if the allocator is `demandPaged`. -/
  touched : Table Nat Bool

/-- The mappings of one address space, on its host. -/
structure Vm where
  pages : PageMap
  /-- Where `mremap` may have left pages that `pages` does not show. No range is ever dropped. -/
  maybeMapped : List PageRange
  /-- Among these is each page below the main stack that `endsRun`. -/
  runEnds : List Nat
  /-- Threads in calls that map or unmap pages, and where free pages may be in use meanwhile. -/
  remapping : List (U64 × PageRange)
  /-- Parts of buffers that calls under way expect to fault. -/
  expectedFaults : List (U64 × Buffer)
  /-- Freed pages that calls under way may fill. -/
  borrowed : Table Nat Bool
  /-- `MADV_FREE` was used. -/
  hasFreed : Bool
  /-- Pages on which processors allow no more than their rights. -/
  rightsExact : Table Nat Bool
  forkAdvice : Table Nat ForkAdvice
  /-- The frames that were loaded. -/
  initialFrames : FrameRange
  /-- For each loaded segment, its last pages with no file behind them, if any. -/
  bss : List PageRange
  /-- Frames that may have come from a file, are loaded, stack, droppable or sealed, or were gained
  when such pages grew. -/
  immovable : List FrameRange
  /-- The pages that `mseal` has sealed. -/
  sealed : Table Nat Bool
  /-- Pages that may be locked, as by `mlock`. -/
  locked : Table Nat Bool
  /-- New mappings are locked (`MCL_FUTURE`). -/
  locksNew : Bool
  /-- The mappings of files that the world has not let go of, newest first. -/
  files : List FileMap
  /-- The number of the next mapping of a file. -/
  nextMapping : Nat
  /-- At each page, the number of the last file mapping put there. -/
  lastMapping : Table Nat Nat
  (startBrk brk : Nat)
  stack : MainStack
  savedAuxv : Auxv
  /-- Threads that wait on futexes, oldest first. -/
  futexQueue : List (Nat × FutexKey)
  /-- Those among them that wait on several words. -/
  waitingOnMany : List Nat
  piLocks : List PiLock
  /-- The kinds of `membarrier` that are registered. -/
  barriers : List Nat
  /-- How many pages are `mappedSinceExec` or were ever gained by the stack, and how many are
  `isResident`. -/
  (mapped resident : Nat)
  /-- Requests to the allocator with the pages they got, and `noteChange`, newest first. -/
  allocHistory : List (AllocRequest × Option PageRange)
  boot : Boot

/-- Memory, as one address space sees it. -/
structure MmState extends frames : Frames, vm : Vm

/-! ## Processes -/

/-- What the threads share about signals. -/
structure Signals where
  actions : Table Signo Sigaction
  /-- Oldest first. -/
  pending : List SigInfo
  /-- POSIX timers, by number. -/
  timers : Table (Bits 32) TimerState
  /-- Threads that may have been woken for a signal that is gone, so a wait may end for nothing and
  they may leave signals to other threads. -/
  spuriouslyWoken : List Nat
  /-- A signal for the process for which only the thread that it names was woken. -/
  picked : Option SigInfo
  /-- Signals for the process, with threads that were woken for them. -/
  wokenFor : List (Signo × Nat)
  /-- Threads that have joined a stop, or taken a signal to start one. CONT empties the list. -/
  halting : List Nat
  stopped : Bool
  /-- Default actions spare process 1 of a PID namespace, until it faults without a handler. -/
  unkillable : Bool
  /-- The size of the XSAVE area in the frame of a handler. -/
  xsaveSize : Nat
  /-- The XSAVE areas stored in frames of handlers. -/
  savedXsave : List SavedRegs

/-- The process and its threads. -/
structure ThreadGroup where
  pid : U64
  /-- It is the first process. -/
  isRoot : Bool
  /-- All its threads. Those that are letting go of memory have left `tasks`. -/
  threads : List Nat
  tasks : List KernelTask
  /-- Those that have left and may still own locks. -/
  ending : List KernelTask
  /-- The numbers of new threads that may not run yet. -/
  unborn : List U64
  /-- The numbers of threads that have ended, with their last masks if these are known. -/
  lastMasks : List (U64 × Option U64)
  /-- The sizes of their alternate signal stacks. -/
  lastStacks : List U64
  /-- How the process ends, once it is `dying`. -/
  groupExit : Option ExitStatus
  /-- Threads that are adding a filter, and whether it is for all. -/
  addingFilter : List (Nat × Bool)
  /-- With permission to use AMX tile data, the size that a new alternate stack must exceed. -/
  tileGrant : Option U64
  /-- It got the address space by `vfork`. -/
  inVfork : Bool
  /-- The number of the thread that made it, which waits for it after `vfork`. -/
  madeBy : U64
  /-- The thread with which it began. This names it, as numbers are given again. -/
  firstThread : Nat
  /-- The `firstThread` of the parent that it got, if that was in the model. -/
  parent : Option Nat
  /-- The flags of each `unshare` and `setns` so far, even in its ancestors and earlier programs. -/
  unshared : U64
  /-- The waiters that its futex calls serve first, in this order. -/
  wakeFirst : List Nat
  /-- A private word at `clearChildTid` is cleared even in a `dying` process. -/
  endsLate : Bool
  /-- None while another process may share the table. -/
  fds : Option FdTable
  openFiles : OpenFiles
  /-- As in `Launch`, until `forgetFds`. -/
  lowestFds : Bool
  /-- The soft limit on new descriptors (`RLIMIT_NOFILE`), if it is known. -/
  fdLimit : Option Nat
  /-- As in `Launch`. -/
  refusals : List Errno
  /-- The attributes of threads are followed. -/
  keepsIds : Bool
  readings : List Reading

/-- Every thread has been told to end, except one whose `execve` is replacing the program. -/
abbrev ThreadGroup.dying (g : ThreadGroup) : Bool := g.groupExit.isSome

/-- Where the vDSO is, and the calls to it. -/
structure VdsoMap where
  /-- The pages of the vDSO and its data. -/
  vdso : PageRange
  /-- The addresses of its functions, with the calls they stand for. -/
  vdsoEntries : List (U64 × Sysno)
  /-- Calls that a signal stopped. -/
  interruptedVdso : List SavedRegs
  /-- The places in frames of the seeds of `getrandom`, with the addresses of those in use. -/
  seeds : List (Nat × Option Nat)

structure ProcessState extends signals : Signals, group : ThreadGroup

/-- An address space, and the processes that use it. `vfork` adds a user. -/
structure Space where
  vm : Vm
  vdsoMap : VdsoMap
  users : List ProcessState

/-- A child that a process in the model made, and whose end sends SIGCHLD. -/
structure KnownChild where
  (parent pid : U64)
  /-- The value of `births` when it had become visible. -/
  born : Option Nat
  inModel : Bool
  /-- How it left the model, if it has. -/
  status : Option ExitStatus

/-- Children that Linux keeps for their parents, unless a wait under way has collected them. -/
structure Family where
  children : List KnownChild
  /-- How many children have become visible. -/
  births : Nat
  /-- Threads whose last wait has no reply, or only a refusal. -/
  waiters : List Nat

def Family.empty : Family := ⟨[], 0, []⟩

/-- The whole state, arranged around the current process and its address space. -/
structure State extends mm : MmState, vdsoMap : VdsoMap, current : ProcessState where
  /-- The other users of the address space. -/
  sharers : List ProcessState
  otherSpaces : List Space
  /-- How the first process ended, once it has. -/
  rootStatus : Option ExitStatus
  family : Family

/-- What stays in the model. The rest is part of the world. A child of `vfork` stays at least until
it gives the address space back. -/
structure Scope where
  /-- Children of `fork`, by the registers with which they start. -/
  children : UserRegs → Bool
  /-- Programs that `execve` starts. -/
  programs : NextProgram → Bool

def Scope.alone : Scope := ⟨fun _ => false, fun _ => false⟩

/-! ## The current process -/

def State.space (x : State) : AddressSpace := x.pages.space

def onMm (f : MmState → MmState) (x : State) : State := { x with mm := f x.mm }

def State.task (x : State) (i : Nat) : KernelTask :=
  (x.tasks.find? (·.thread == i)).getD (.new i 0#64 0#64 0#64)

def updateTask (i : Nat) (f : KernelTask → KernelTask) (x : State) : State :=
  { x with tasks := x.tasks.map fun t => if t.thread == i then f t else t }

/-- The users of the space: its threads, and those of the sharers that are not dying. -/
def State.mmUsers (x : State) : List Nat :=
  (x.tasks ++ (x.sharers.filter (!·.dying)).flatMap (·.tasks)).map (·.thread)

/-- All threads of the processes in the space, with those that are ending. -/
def State.spaceThreads (x : State) : List Nat := (x.current :: x.sharers).flatMap (·.threads)

def State.singleThreaded (x : State) : Bool := x.tasks.length == 1 && x.sharers.isEmpty

/-- The first status stays, but a process can still be killed on its way to another program. -/
def setGroupExit (status : ExitStatus) (x : State) : State :=
  { x with groupExit := (x.groupExit.filter (·.nextProgram.isNone)).or (some status) }

/-! ## All processes -/

def State.alone (x : State) : Bool := x.sharers.isEmpty && x.otherSpaces.isEmpty

def State.spaces (x : State) : List Space :=
  ⟨x.vm, x.vdsoMap, x.current :: x.sharers⟩ :: x.otherSpaces

def State.processes (x : State) : List ProcessState := x.spaces.flatMap (·.users)

/-- What is left without the current process. -/
def State.spacesLeft (x : State) : List Space :=
  if x.sharers.isEmpty then x.otherSpaces else ⟨x.vm, x.vdsoMap, x.sharers⟩ :: x.otherSpaces

/-- The state with these spaces, in which the first process that passes the test is current. -/
def State.focus (x : State) (spaces : List Space) (test : ProcessState → Bool) : Option State := do
  let space ← spaces.find? (·.users.any test)
  let user ← space.users.find? test
  pure { x with
    vm := space.vm, vdsoMap := space.vdsoMap, current := user, sharers := space.users.eraseP test
    otherSpaces := spaces.eraseP (·.users.any test) }

/-- Change the process that passes the test, if there is one. It becomes current. -/
def onProcess (test : ProcessState → Bool) (f : State → State) (x : State) : State :=
  ((x.focus x.spaces test).map f).getD x

def onProcessOf (i : Nat) : (State → State) → State → State := onProcess (·.threads.contains i)

abbrev onPid (id : U64) : (State → State) → State → State := onProcess (·.pid == id)

/-- The process of thread `i` becomes the current one. -/
def switchTo (i : Nat) : State → State := onProcessOf i fun x => x

/-- Change the mappings of every space, but not the frames. -/
def onEachVm (f : MmState → MmState) (x : State) : State :=
  { x with
    vm := (f x.mm).vm
    otherSpaces := x.otherSpaces.map fun y => { y with vm := (f ⟨x.frames, y.vm⟩).vm } }

end X86.User.Linux
