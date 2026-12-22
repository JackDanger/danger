-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86Demo.ProofInfra.Wp

/-! The weakest precondition of part of an instruction, in terms of its working registers. -/

@[expose] public section
namespace X86.User
open Sem
variable {α : Type}

/-- What is fixed during an instruction. -/
structure WpEnv where
  config : UserConfig
  space : AddressSpace
  footprint : Footprint
  onFault : Exception → InstrState → Prop
  env : Env

def WpEnv.Wp (s : WpEnv) (t : Prog α) (x : InstrState) (Q : α → InstrState → Prop) : Prop :=
  User.Wp s.config s.space s.footprint Q s.onFault t x

def WpEnv.Runs (s : WpEnv) (m : Sem α) (r : Regs) (x : InstrState)
    (Q : α → Regs → InstrState → Prop) : Prop :=
  s.Wp (m s.env r) x fun a => Q a.1 a.2

/-- A mapped address may still fault. `onFault` accepts that, with `delayed` set. -/
def WpEnv.Restarts (s : WpEnv) (x : InstrState) : Prop :=
  ∀ la acc cause, (s.space.lookup acc.kind la.toNat).isSome →
    s.onFault (.pageFault la acc cause) { x with delayed := true }

/-- 64-bit code with null data segments, FS in the lower half, no single-step or alignment traps,
and protection key 0 unrestricted. -/
structure Plain (u : UserRegs) : Prop where
  code : u.cs.codeSize = .code64
  noStep : u.systemFlags.tf = false
  noAlignment : u.systemFlags.ac = false
  keys : u.pkru.slice 0 2 = 0#2
  data : nullDataSegments u
  base : u.fs.base.toNat < 2 ^ 47 - pageBytes

structure Ordinary (h : UserConfig) (r : Regs) : Prop where
  user : Plain r.user
  system : UserMode h r.system
  hidden : NothingPending r.hidden

def Decodes (cpu : CpuModel) (bytes : List Byte) (i : Instr) : Prop :=
  ∀ apx, decodeBytes ⟨cpu, .long64, apx, false⟩ bytes = some i

/-- The registers once an instruction of this length is fetched. -/
def fetched (u : UserRegs) (length : Nat) : UserRegs :=
  { u with rip := u.rip + Bits.ofNat 64 length, systemFlags.rf := false }

/-! ## Integer instructions -/

structure IntRegs where
  gpr : Table Gpr U64
  rip : U64
  flags : Flags

def intRegs (u : UserRegs) : IntRegs := ⟨u.gpr, u.rip, u.flags⟩

def withIntRegs (r : Regs) (a : IntRegs) : Regs :=
  { r with gpr := a.gpr, rip := a.rip, flags := a.flags }

def IntRegs.set (a : IntRegs) (g : Gpr) (v : U64) : IntRegs := { a with gpr := a.gpr.set g v }

/-- The instruction changes only these registers and memory. `a.rip` is the address after it. -/
def WpEnv.Computes (s : WpEnv) (i : Instr) (a : IntRegs) (x : InstrState)
    (Q : IntRegs → Contents → Prop) : Prop :=
  ∀ r, Ordinary s.config r → intRegs r.user = a → s.Runs i.dispatch r x fun _ r' y =>
    y.saved = x.saved ∧ ∃ b, r' = withIntRegs r b ∧ Q b y.mem

end X86.User
