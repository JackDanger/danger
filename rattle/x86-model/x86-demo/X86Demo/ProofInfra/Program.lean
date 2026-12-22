-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Kernel
public import X86Demo.Output
public import X86Demo.ProofInfra.Bytes
public import X86Demo.ProofInfra.Follows
public import X86Demo.ProofInfra.Sem

/-! One-thread programs of integer instructions and system calls on Linux. Their proofs do not
mention paging or interrupts. -/

@[expose] public section
namespace X86.User.Linux
variable {σ ω : Type}

abbrev Scope.linux (scope : Scope) : Kernel interface State := kernel .any scope

structure Program (σ : Type) where
  scope : Scope
  At : σ → IntRegs → View interface State → Prop
  Next : σ → σ → Prop

/-- Nothing is known of the file. -/
def State.Inherits (x : State) (i n : Nat) : Prop :=
  ((x.since i x.fds).fdInfo n).kind = none ∧ ((x.since i x.fds).fdInfo n).access = none
    ∧ x.openFiles.names.get n = none ∧ x.tasks.length = 1

/-- The descriptor is not known to be closed. -/
def State.Has (x : State) (i n : Nat) : Prop := ((x.since i x.fds).fdState n == .free) = false

structure State.Plain (x : State) (i : Nat) : Prop where
  single : x.tasks.length = 1
  alive : x.groupExit = none
  going : x.stopped = false
  unseen : x.exitObservable = false
  noSequences : (x.task i).rseq = 0#64
  noHandlers : ∀ number, x.disposition number ≠ .handle
  held : ∀ g, g ∈ x.pending → sigismember (x.task i).blocked g.signo
  own : x.tasks = [x.task i]
  uncut : (x.task i).sigpending = false
  unwoken : x.spuriouslyWoken = []
  unfiltered : (x.task i).seccomp.Passes .write ∧ (x.task i).seccomp.Passes .exit_group
  root : x.isRoot
  unread : x.readings = []
  inherited : ∀ n, x.Inherits i n
  output : x.Has i 1

variable (subset : InstrSet) (h : UserConfig) (f : Footprint) (W : World interface ω)
    (goal : TraceSpec interface)
  (i : Nat) (p : Program σ)

def Program.plan : Spec interface State σ where
  Inv x u v := Plain u ∧ v.kernel.Plain i ∧ p.At x (intRegs u) v
  Next := p.Next

def Program.After (x : σ) (a : IntRegs) (v : View interface State) : Prop :=
  ∃ y, p.Next x y ∧ p.At y a v

/-- The bytes at RIP are this instruction of the subset, and `after` follows them. -/
structure Fetches (a : IntRegs) (v : View interface State) (bytes : List Byte) (insn : Instr)
    (after : U64) : Prop where
  code : PointsTo v.kernel.space f v.mem .execute a.rip.toNat bytes
  low : a.rip.toNat + bytes.length ≤ 2 ^ 47
  decodes : ∀ j, Decodes (h.cfg.cpu j) bytes insn
  next : a.rip + Bits.ofNat 64 bytes.length = after
  inSubset : ∀ r, Ordinary h r → intRegs r.user = a → subset r bytes (some insn)

inductive Program.Steps (x : σ) (a : IntRegs) (v : View interface State) : Prop
  | compute {bytes : List Byte} {insn : Instr} {next : U64}
      (fetches : Fetches subset h f a v bytes insn next)
      (computes : ∀ onFault j saved,
        let s : WpEnv := ⟨h, v.kernel.space, f, onFault, ⟨h.cfg.cpu j, saved⟩⟩
        Ordinary h saved → intRegs saved.user = a → s.Restarts ⟨saved, v.mem, false⟩ →
        s.Computes insn { a with rip := next } ⟨saved, v.mem, false⟩ fun b m =>
          p.After x b { v with mem := m }) : Steps x a v
  | call {bytes : List Byte} {next : U64}
      (fetches : Fetches subset h f a v bytes (.far .syscall) next)
      (stay : ∀ u rcx r11, Plain u → v.kernel.Plain i →
        intRegs u = { (a.set .rcx rcx).set .r11 r11 with rip := next } →
        KernelProgWp f p.scope.linux W goal i ((p.plan i).After x false)
          (syscall .any p.scope i u) [] v) : Steps x a v

end X86.User.Linux
