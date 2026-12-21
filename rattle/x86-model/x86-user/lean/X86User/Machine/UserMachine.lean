-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Machine.Memory
public import X86User.Machine.Entry
public import X86User.Machine.Kernel

/-! The state of a process and those of its descendants that are in the model. Each thread has its
own store buffer in the machine's memory. -/

@[expose] public section

/-- To memory, a thread is a processor. -/
abbrev X86.Agent.thread (i : Nat) : Agent Nat := .processor i

namespace X86.User

/-- A pinned buffer, with the physical addresses it had when it was pinned. -/
structure Pin where
  buffer : Buffer
  loc : Loc
  /-- Others may write it. -/
  loose : Bool

/-- What a thread in the kernel has pinned. -/
structure Pins where
  held : List Pin
  /-- The bytes stored by `KernelStep.copyOut`, which may write them again. -/
  written : Loc
  /-- The bytes that others may have written. Only those under a loose pin count. -/
  contested : Loc

def Pins.empty : Pins := ⟨[], [], []⟩

/-- A thread is absent, between instructions, inside one, or in the kernel. -/
inductive Thread (I : Interface) (κ : Type)
  | absent
  | ready (u : UserRegs)
  /-- Inside an instruction, with the registers that a fault restores. It is `delayed` once it
  has met a fault of paging (`UserStep.pageFault`). -/
  | running (saved : Regs) (delayed : Bool) (rest : Prog Regs)
  | inKernel (pins : Pins) (rest : KernelProg I κ UserRegs)

/-- Threads by index. One that has ended keeps its place. -/
abbrev Threads (I : Interface) (κ : Type) : Type := List (Thread I κ)

/-- `status` is set when the last process ends. -/
structure UserMachine (I : Interface) (κ : Type) where
  threads : Threads I κ
  kernel : κ
  mem : Memory Nat
  status : Option I.Status

variable {I : Interface} {κ : Type}

/-- Past the end of the list, threads are absent. -/
def Threads.get : Threads I κ → Nat → Thread I κ
  | [], _ => .absent
  | t :: _, .zero => t
  | _ :: rest, .succ i => get rest i

/-- The list grows as needed. -/
def Threads.set : Threads I κ → Nat → Thread I κ → Threads I κ
  | [], .zero, t => [t]
  | [], .succ i, t => .absent :: set [] i t
  | _ :: rest, .zero, t => t :: rest
  | first :: rest, .succ i, t => first :: set rest i t

def Thread.born (child : UserRegs) : (hold : Option (κ → Bool)) → Thread I κ
  | none => .ready child
  | some free => .inKernel .empty (.ask (.block free) fun _ => .ret child)

abbrev Thread.entering (K : Kernel I κ) (i : Nat) (u : UserRegs) (e : KernelEntry) : Thread I κ :=
  .inKernel .empty (K.enter i u e)

def UserMachine.setThread (s : UserMachine I κ) (i : Nat) (t : Thread I κ) : UserMachine I κ :=
  { s with threads := s.threads.set i t }

def Thread.isAbsent : Thread I κ → Bool
  | .absent => true
  | _ => false

def Thread.isRunning : Thread I κ → Bool
  | .running _ _ _ => true
  | _ => false

/-- The thread is not inside an instruction, and its stores have reached memory. -/
def UserMachine.drained (s : UserMachine I κ) (thread : Nat) : Bool :=
  s.mem.drained (.thread thread) && !(s.threads.get thread).isRunning

/-- Thread `j` can start, which leaves the kernel in state `x`. It gets the next index. -/
structure UserMachine.CanStart (s : UserMachine I κ) (admit : Nat → κ → Option κ) (j : Nat)
    (x : κ) : Prop where
  next : j = s.threads.length
  admitted : admit j s.kernel = some x

/-- Memory as thread `i` sees it. -/
abbrev UserMachine.memView (s : UserMachine I κ) (i : Nat) : Contents := s.mem.view (.thread i)

variable (h : UserConfig) (K : Kernel I κ) (s : UserMachine I κ)

/-- The state as thread `i` sees it. -/
def UserMachine.seenBy (i : Nat) : UserMachine I κ := { s with kernel := K.viewOf i s.kernel }

/-- The space of the thread that sees this state. -/
def UserMachine.space : AddressSpace := K.space s.kernel

/-- What the kernel may use for that thread. -/
def UserMachine.reach : AddressSpace := K.reach s.kernel

abbrev UserMachine.loc (x : Buffer) : Loc := x.loc (s.reach K)

def UserMachine.Serves (i : Nat) : MemEvent → Memory Nat → Prop :=
  Memory.Serve h.cfg.profile s.mem (.thread i)

end X86.User
