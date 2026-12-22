-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Bpf
public import X86User.Linux.Return

/-! Filters that a process puts on its own calls, and what happens in place of a refused call. -/

@[expose] public section
namespace X86.User.Linux

/-! ## Running a filter -/

/-- The input of a filter, by offset: the number of the call, the architecture, the address of the
call, which the model does not know, and the arguments. -/
def seccompData (number : Nat) (args : List U64) (offset : Nat) : Option (Bits 32) :=
  if offset == 0 then some (Bits.ofNat 32 number)
  else if offset == 4 then some AUDIT_ARCH_X86_64
  else if offset <ᵇ 16 then none
  else some ((args.getD (offset / 8 - 2) 0#64).slice (8 * (offset % 8)) 32)

/-- The action is in the upper half, and its data in the lower. Errors are capped. -/
def SeccompAction.decode (v : Bits 32) : Option SeccompAction :=
  let code := v.field 0 16
  let error := errno (min code MAX_ERRNO)
  ([(SECCOMP_RET_ALLOW, none), (SECCOMP_RET_LOG, none), (SECCOMP_RET_ERRNO, some error),
    (SECCOMP_RET_TRAP, some (trap (v.slice 0 16))),
    (SECCOMP_RET_KILL_THREAD, some (killThread SIGSYS)),
    (SECCOMP_RET_KILL_PROCESS, some killProcess)].lookup (v.toNat - code)).getD (some other)

def SeccompFilter.ofProgram (program : List U64) : SeccompFilter := fun number args =>
  match runBpf (seccompData number args) ⟨0#32, 0#32, [], 0⟩ program with
  | none => some .other
  | some v => SeccompAction.decode v

/-- Strict mode allows four calls and kills the thread at any other. -/
def SeccompFilter.strict : SeccompFilter := fun number _ =>
  if Sysno.among [.read, .write, .exit, .rt_sigreturn] number then none
  else some (.killThread SIGKILL)

/-! ## Adding a filter -/

/-- Linux's order, with what the model leaves out on top. -/
def severity : Option SeccompAction → Nat
  | none => 0
  | some (.errno _) => 1
  | some (.trap _) => 2
  | some (.killThread _) => 3
  | some .killProcess => 4
  | some .other => 5

/-- The harshest answer counts, and the newest among equals. No filter sees `Sysno.probes`. -/
def SeccompFilter.over (new old : SeccompFilter) : SeccompFilter := fun number args =>
  let newer := new number args
  let older := old number args
  if severity newer <ᵇ severity older || Sysno.probes.contains number then older else newer

/-- Nothing is claimed where they differ. -/
def SeccompFilter.agreed (one two : SeccompFilter) : SeccompFilter := fun number args =>
  if one number args == two number args then one number args else some .other

/-- No other thread has a filter that thread `i` lacks. -/
def State.canShareFilter (x : State) (i : Nat) : Bool :=
  x.dying || x.tasks.all (·.filterAdders.isPrefixOf (x.task i).filterAdders)

/-- Threads may have the old filter or the new one. -/
def beginFilter (i : Nat) (new : SeccompFilter) (shared : Bool) (x : State) : State :=
  let after := new.over (x.task i).seccomp
  expose i { x with
    tasks := x.tasks.map fun t => if shared then { t with seccomp := after.agreed t.seccomp } else t
    addingFilter := (i, shared) :: x.addingFilter }

/-- What a thread has after a call that began in `old`. -/
def endFilter (i : Nat) (new : SeccompFilter) (added : Bool) (old : State) (t : KernelTask) :
    KernelTask :=
  let caller := old.task i
  let same := (old.tasks.find? (·.filterAdders == t.filterAdders)).getD t
  if added then
    { t with seccomp := new.over caller.seccomp, filterAdders := caller.filterAdders ++ [i] }
  else { t with seccomp := same.seccomp }

/-- A filter that is `shared` goes to all threads with those of the caller. What it changes is
undefined until all have it, and for good in a dying process. It must not overlap another addition,
nor begin during a `fork`, as Linux copies filters later than pages. -/
def addFilter (i : Nat) (new : SeccompFilter) (shared : Bool) (world : M U64) : M U64 := do
  let x ← getModifyState (beginFilter i new shared)
  demand (x.addingFilter.all (!shared && !·.2) && !(shared && x.forking))
  let result ← toWord (world.interpret (onReply fun a y =>
    admitIf (· != 0#64 || !shared || y.canShareFilter i) a.result y))
  let done := fun (t : KernelTask) =>
    if shared || t.thread == i then endFilter i new (result == 0#64) x t else t
  modifyState fun y =>
    if y.dying then y
    else { y with tasks := y.tasks.map done, addingFilter := y.addingFilter.filter (·.1 != i) }
  ofWord result

/-- A 16-byte header has the number of instructions and their address. The world checks them. No
row has the flag for a listener. What strict mode does to RDTSC is left to the claim (L20). -/
def seccomp (i : Nat) (op : Nat) (flags a : U64) : M U64 := do
  let world := fun more => external i .seccomp (Bits.ofNat 64 op :: flags :: more)
  if op == SECCOMP_SET_MODE_FILTER && a != 0#64 then
    let header ← pinRead a 16
    let count := (u64At header 0).field 0 16
    let bytes ← pinRead (u64At header 8) (8 * count)
    let word := fun k => u64At ((bytes.drop (8 * k)).take 8) 0
    addFilter i (.ofProgram ((List.range count).map word))
      (has flags (Bits.ofNat 64 SECCOMP_FILTER_FLAG_TSYNC))
      (world [u64At header 8, Bits.ofNat 64 count])
  else if op == SECCOMP_SET_MODE_STRICT && flags == 0#64 then addFilter i .strict false (world [a])
  else world [a]

def prctlSeccomp (i : Nat) (mode a : U64) : M U64 := do
  if mode.toNat == SECCOMP_MODE_STRICT then seccomp i SECCOMP_SET_MODE_STRICT 0#64 0#64
  else
    demand (mode.toNat == SECCOMP_MODE_FILTER)
    seccomp i SECCOMP_SET_MODE_FILTER 0#64 a

/-! ## Refused calls -/

/-- The details are the address after the call, its number and the architecture. -/
def forceSigsys (i : Nat) (u : UserRegs) (code : Bits 16) : State → State :=
  forceInfo i SIGSYS SYS_SECCOMP
    (Bits.zext 256 (AUDIT_ARCH_X86_64 ++ (u.gpr.get .rax).slice 0 32 ++ u.rip))
    (some (code.zext 32, 0#32))

/-- The default action is fixed for good. -/
def killBySigsys (i : Nat) (u : UserRegs) : M UserRegs := do
  demand (!isErrno (u.gpr.get .rax) || errnoOf (u.gpr.get .rax) <ᵇ ERESTARTSYS)
  modifyState fun x => forceSigsys i u 0#16
    { x with actions := x.actions.set SIGSYS ⟨SIG_DFL, SA_IMMUTABLE, 0#64, 0#64⟩ }
  void (deliverSignal i u)
  exitGroup i (.killed SIGSYS)

/-- An error that `asksToRepeat` does so if Linux looks for signals. A handler finds the registers
as they were at the call. Killing the only thread by SIGSYS acts as `killProcess`, unless Linux
still counts a thread that is ending. -/
def refuseSyscall (i : Nat) (u : UserRegs) : SeccompAction → M UserRegs
  | .errno code => do
    demand (code ≤ᵇ ERESTARTNOHAND)
    when (asksToRepeat code) do
      demand (!(u.gpr.get .rax).bit 31)
      refreshRseq i (← get)
      when (← looksForSignals i) (modifyState (setSigpending i))
    syscallReturn i u (negErrno code)
  | .trap code => do
    demand (!isErrno (u.gpr.get .rax))
    modifyState (forceSigsys i u code)
    deliverSignal i u
  | .killThread signo => do
    let last := (← get).tasks.length == 1 && dumpsCore signo
    if !(← chance .zombieFound) && last then killBySigsys i u else exitThread i (.killed signo)
  | .killProcess => killBySigsys i u
  | .other => unmodelled

end X86.User.Linux
