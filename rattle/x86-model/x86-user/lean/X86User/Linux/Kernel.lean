-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Machine.Entry
public import X86User.Machine.Kernel
public import X86User.Linux.Execve.Call
public import X86User.Linux.Signal.Fault
public import X86User.Linux.Syscalls
public import X86User.Linux.WorldActions

/-! Linux. A call or flag that `syscall` does not cover and a bad pointer given to a call are
undefined, unless a definition gives the error, as for `unassigned` numbers, `probeReadable`,
`failIfFaults` and `marshalFault`. A fault on an access that is `unspecified` is undefined too,
unless `pageFault` serves it. -/

@[expose] public section
namespace X86.User.Linux

/-- Numbers of no call. Besides `Sysno.unimplemented`, Linux skips 337 to 423 and has none from
`calls` up. Left out are those of x32, which adds `X32_SYSCALL_BIT` and has calls of its own up to
547. -/
def unassigned (calls number : Nat) : Bool :=
  Sysno.unimplemented.contains number || (337 ≤ᵇ number && number <ᵇ 424)
    || (calls ≤ᵇ number && (number <ᵇ X32_SYSCALL_BIT || X32_SYSCALL_BIT + max calls 548 ≤ᵇ number))

variable (A : Allocator) (scope : Scope)

def dispatch (i : Nat) (u : UserRegs) : M UserRegs :=
  match Sysno.decode (callNumber u) with
  | some .rt_sigreturn => sigreturn i u
  | some .arch_prctl => archPrctl i u ((u.gpr.get .rdi).field 0 32) (u.gpr.get .rsi)
  | some .execve => execve scope i u
  | some .execveat => execveat scope i u
  | some .rseq => do rseqReturn i u (← toWord (doSyscall A scope i u .rseq))
  | some call => do syscallReturn i u (← toWord (doSyscall A scope i u call))
  | none => do
    demand (unassigned (← get).boot.calls (callNumber u))
    syscallReturn i u (negErrno ENOSYS)

/-- Runs the interrupted call again. The time of a futex wait must still be valid. -/
def restartSyscall (i : Nat) (u : UserRegs) : M UserRegs := do
  match ((← getModifyState (setRestart i .unknown)).task i).restartBlock with
  | .unknown => unmodelled
  | .interrupted => syscallReturn i u (negErrno EINTR)
  | .again number args => do
    demand (args == syscallArgs u)
    when (number.field 0 32 == Sysno.futex.number) do
      demand (validTimespec (← pinRead (u.gpr.get .r10) 16))
    dispatch A scope i { u with gpr := u.gpr.set .rax number }

def syscall (i : Nat) (u : UserRegs) : M UserRegs := do
  match ((← get).task i).seccomp (callNumber u) (syscallArgs u) with
  | some action => refuseSyscall i u action
  | none =>
    if callNumber u == Sysno.restart_syscall.number then restartSyscall A scope i u
    else dispatch A scope i u

/-- A fault may end with no signal and no change here, as when Linux gives up on it or maps a page
past the end, but not for ever. The count is kept under `mmap`. -/
def orRetry (i : Nat) (u : UserRegs) (serve : M UserRegs) : M UserRegs := do
  if ← boundedChance i .mmap .fails then exitToUser i u else serve

/-- A 64-bit IRET to user code, from a frame as Linux would make it, with no system flag but IF and
RF. It serializes. This is user code, so it returns even in a dying process. The frame is read
again, so its pages must not have just appeared, as zeros or on demand. -/
def iret (i : Nat) (u : UserRegs) : M UserRegs := do
  let sp := u.gpr.get .rsp
  demand ((← pinRead u.rip 2) == [0x48#8, 0xCF#8] && sp.field 0 3 == 0 && !A.demandPaged)
  let word := u64At (← pinRead sp 40)
  demand ((word 8).slice 0 16 == USER_CS && (word 32).slice 0 16 == USER_DS
    && word 0 != 0#64 && [word 0, word 24].all (← get).isUserAddress
    && Bits.subsetOf (word 16 ||| u.systemFlags.toBits) 0xFFFFFFFF00010ED7#64)
  request (.flushCode fun _ thread _ => thread == i)
  clobberOnReturn { clearResume u with
    rip := word 0, gpr := u.gpr.set .rsp (word 24), flags := .ofBits (word 16) }

/-- Linux refuses to grow the stack, or grows it and starts the instruction again if the new page
allows the access (a fetch counts as a load). A SEGV that is due may stand for a refusal
(`pagingError`). -/
def faultBelowStack (i : Nat) (u : UserRegs) (la : U64) (kind : AccessKind) (x : State) :
    M UserRegs := do
  let page := pageOf la
  let refuse := signalPageFault i u la kind x.mm
  let due := x.pending.any fun g =>
    g.signo == SIGSEGV && !g.processDirected && (x.task i).accepts g
  if (← chance .fails) && due then deliverSignal i u
  else if (← chance .fails) && !x.mustGrowTo page then refuse
  else if A.demandPaged then
    if ← askToGrow A page then exitToUser i u else refuse
  else
    modifyMm (extendStack page)
    if x.mustFault (if kind == .execute then .read else kind) la then
      signalPageFault i u la kind (extendStack page x.mm)
    else exitToUser i u

/-- A fault on a promised page is paging: the instruction starts again. The vDSO is not executable
in the space, so a call to it arrives as a fault, as does a write to a freed page. A load that
faults there may find it dropped. `runVdso` leaves any other `unspecified` fault undefined. -/
def pageFault (i : Nat) (u : UserRegs) (la : U64) (acc : Access) : M UserRegs := do
  let x ← get
  let page := pageOf la
  if (x.space.lookup acc.kind la.toNat).isSome then
    faultIn A ⟨page, 1⟩
    exitToUser i u
  else if readsBreakpointGate la acc then breakpoint i u
  else if readsUserCodeEntry la acc then iret A i u
  else if x.triesToGrow page then faultBelowStack A i u la acc.kind x
  else if x.mustFault acc.kind la then signalPageFault i u la acc.kind x.mm
  else if x.pastEof acc.kind page then orRetry i u (signalPageFault i u la acc.kind x.mm)
  else if acc.kind == .write && x.lazyFree page then
    orRetry i u do
      reuseFreed page
      returnLive i u (← get)
  else if acc.kind == .read && (x.space.lingering page).isSome then
    dropLazyFree page
    faultIn A ⟨page, 1⟩
    returnLive i u (← get)
  else runVdso i u x

def fault (i : Nat) (u : UserRegs) (e : Exception) : M UserRegs :=
  let signal := signalFault i u e.vector []
  match e with
  | .pageFault la acc _ => pageFault A i u la acc
  | .divideError => signal SIGFPE FPE_INTDIV u.rip
  | .debug .singleStep => signalFault i (clearResume u) e.vector [] SIGTRAP TRAP_TRACE u.rip
  | .invalidOpcode => signal SIGILL ILL_ILLOPN u.rip
  | .xfd _ => tileFault i u
  | .stackFault c => signalFault i u e.vector [(Sigframe.err, c.toBits)] SIGBUS SI_KERNEL 0#64
  | .generalProtection ⟨.none, _⟩ => do
    demandNotEmulated u.rip
    signalFault i (clearResume u) e.vector [] SIGSEGV SI_KERNEL 0#64
  | .alignmentCheck _ => do
    demand u.systemFlags.ac
    signal SIGBUS BUS_ADRALN 0#64
  | .x87Error => floatFault i u e u.x87.status.raised u.x87.control.masked
  | .simdError => floatFault i u e u.mxcsr.raised u.mxcsr.masked
  | _ => unmodelled

/-- Running the vDSO, writing to a freed page, growing the stack and the table reads of INT 3 and
IRET are emulated. Other accesses fault if `mustFault`, or if `A` is `demandPaged` and the page is
untouched. -/
def unpromised (x : State) (kind : AccessKind) (la : U64) : Unpromised :=
  let page := pageOf la
  if (kind == .execute && x.vdso.contains page) || (kind == .write && x.lazyFree page)
    || (kind == .read && (inBreakpointGate la || atUserCodeEntry la))
    || x.triesToGrow page then .emulated
  else if x.mustFault kind la || (A.demandPaged && x.untouched (.of la 1#64) != 0) then .faults
  else .unspecified

def enter (i : Nat) (u : UserRegs) : KernelEntry → M UserRegs
  | .syscall => syscall A scope i u
  | .fault e => fault A i u e
  | .interrupt => exitToUser i u
  | .signal => deliverSignal i u
  | .forked => retFromFork i u

/-- Linux with allocator `A`, for the processes in `scope`. -/
def kernel : Kernel interface State where
  viewOf := switchTo
  space := residentSpace A
  ahead x := if A.demandPaged then .const none else x.stackAhead
  unpromised := unpromised A
  -- Frames not yet used, and those of files.
  forgets x frame := x.nextFrame ≤ᵇ frame || x.shared.get frame
    || x.files.any (·.frames.contains frame)
  enter i u entry := touchingBuffers A (enter A scope i u entry)
  signalPending := State.signalPending
  hasTiles x i := some (x.task i).hasTiles
  effectOf x a := ⟨actionReads a x, actionWrites a x, actionNext a x⟩
  Loads := Loads

end Linux

abbrev linux : Kernel Linux.interface Linux.State := Linux.kernel .any .alone

end X86.User
