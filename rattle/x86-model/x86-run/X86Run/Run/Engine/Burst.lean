-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86Run.Run.Engine.Fetch
import X86Run.Run.Engine.Setup
import X86Run.Run.Engine.State

/-! Many steps of one thread at once. Its stores go straight to memory, translations and decoded
instructions are cached, and what is rare is left to the interpreter. -/
namespace X86.User.Runner
open Decode Linux
variable {κ : Type} (setup : Setup κ)

def Setup.parser : Parser Instr := decode (dialect (setup.host.cfg.cpu 0) (setup.system none))

structure Decoded where
  bytes : List Byte
  instr : Instr
  length : Nat
  counted : length = bytes.length
  fed : setup.parser.run bytes = some instr

abbrev DecodeCache := Array (Option (Decoded setup))

structure Cached (space : AddressSpace) where
  page : Nat
  mapping : Option Mapping
  current : mapping = space.get page

abbrev Tlb (space : AddressSpace) := Array (Cached space)

variable {space : AddressSpace}

@[noinline] def Tlb.miss (t : Tlb space) (ram : Ram) (kind : AccessKind) (la : Nat) :
    Tlb space × Ram × Option PAddr :=
  let found := space.lookup kind la
  (t.setIfInBounds (la / 4096 % 256) ⟨la / 4096, _, rfl⟩, ram.hold (found.getD 0 / 4096), found)

/-- Look up an address, and go on with the result. -/
@[inline] def Tlb.address {α : Type} (t : Tlb space) (ram : Ram) (kind : AccessKind) (la : Nat)
    (k : Tlb space × Ram × Option PAddr → α) : α :=
  match t[la / 4096 % 256]? with
  | some ⟨page, some m, _⟩ =>
    if page = la / 4096 ∧ m.allows kind then k (t, ram, some (m.frame * 4096 + la % 4096))
    else k (t.miss ram kind la)
  | _ => k (t.miss ram kind la)

theorem Tlb.address_eq {α : Type} (t : Tlb space) (ram kind la) (k : _ → α) :
    ∃ u held, held.contents = ram.contents ∧
      t.address ram kind la k = k (u, held, space.lookup kind la) := by
  unfold Tlb.address
  split
  next current _ =>
    split
    next hit =>
      exact ⟨t, ram, rfl, by simp [AddressSpace.lookup, ← hit.1, ← current, Option.filter, hit.2]⟩
    next => exact ⟨_, _, ram.contents_hold _, rfl⟩
  next => exact ⟨_, _, ram.contents_hold _, rfl⟩

/-- The parts of the state that a running thread changes. -/
structure View (space : AddressSpace) where
  saved : Regs
  rest : Prog Regs
  ram : Ram
  tlb : Tlb space

variable (takes : Choice → Bool)

/-- Answer requests up to the end of the instruction or a rare request. -/
def serve (saved : Regs) (ram : Ram) (tlb : Tlb space) (seed : UInt64) : Prog Regs → View space
  | .ask (.any bound) k => serve saved ram tlb (nextSeed seed) (k (uniform bound seed))
  | .ask (.choice d) k => serve saved ram tlb seed (k (takes d))
  | .ask (.translate la acc) k =>
    tlb.address ram acc.kind la.toNat fun (tlb, ram, found) =>
      match found with
      | some a => serve saved ram tlb seed (k (.ok a))
      | none => ⟨saved, .ask (.translate la acc) k, ram, tlb⟩
  | .ask (.fetch loc) k => serve saved ram tlb seed (k (some (loc.map (ram.byte · |>.toBitVec))))
  | .ask (.load loc) k => serve saved ram tlb seed (k (ram.read loc))
  | .ask (.store _ bytes) k => serve saved (ram.write bytes) tlb seed (k ())
  | .ask (.rmw .lock loc f) k =>
    let old := ram.read loc
    serve saved (ram.write (loc.place (f old))) tlb seed (k old)
  | .ask (.fence _) k => serve saved ram tlb seed (k ())
  | .ask (.persist f) k => serve (f saved) ram tlb seed (k ())
  | rest => ⟨saved, rest, ram, tlb⟩

def parse (ram : @& Ram) (a : Nat) : Parser Instr → Nat → Option (List Byte × Instr)
  | .ret x, _ => some ([], x)
  | .next k, left + 1 =>
    let b := (ram.byte a).toBitVec
    (parse ram (a + 1) (k b) left).map fun y => (b :: y.1, y.2)
  | _, _ => none

theorem parse_sound {ram a p left y} (h : parse ram a p left = some y) :
    p.run y.1 = some y.2 := by
  induction left generalizing a p y with
  | zero => cases p <;> cases h; rfl
  | succ left ih =>
    cases p with
    | ret => cases h; rfl
    | next k =>
      obtain ⟨z, g, rfl⟩ := Option.map_eq_some_iff.1 h
      exact @ih _ _ z g
    | _ => cases h

@[noinline] def DecodeCache.add (memo : DecodeCache setup) (ram : @& Ram) (a : Nat) :
    DecodeCache setup :=
  match h : parse ram a setup.parser maxLength with
  | some y => memo.setIfInBounds (a % 2 ^ 20) (some ⟨y.1, y.2, y.1.length, rfl, parse_sound h⟩)
  | none => memo

def holds (ram : @& Ram) (a : Nat) : List Byte → Bool
  | [] => true
  | b :: rest => (ram.byte a).toBitVec == b && holds ram (a + 1) rest

instance {α : Type} [DecidableEq α] : DecidableEq (Table (Bits 2) α) := fun t u =>
  decidable_of_iff (∀ k : Fin 4, t.get (.ofFin k) = u.get (.ofFin k))
    ⟨fun same => Table.ext _ _ fun k => same k.toFin, fun same _ => same ▸ rfl⟩

deriving instance DecidableEq for Selector, SystemTable, SystemSegment, Tss, TableRegister, Cr0,
  Cr3, Cr4, Xcr0, Efer, Dr6, Dr7, DebugCtl, Debug, Star, Sysenter, CetControl, Cet, FredConfig,
  Fred, Uintr, Vmcs, VmxRoot, VmxExit, PauseLoop, DeepWait, Timeout, VmxGuest, SvmGuest, VirtMode,
  Lease, InjectedData, Virt, SystemRegs

/-- Quick when both are the same object, except on Lean 4.36 or later, which has no safe test. -/
@[inline] def quickEq {α : Type} [DecidableEq α] (x y : α) : Decidable (x = y) := by
  first | exact withPtrEqDecEq x y fun _ => inferInstance | infer_instance

@[inline] def same (x y : SystemRegs) : Bool := @decide _ (quickEq x y)

@[inline] def nothingPending : HiddenRegs → Bool
  | ⟨.none, false, .no, false, none, _, _⟩ => true
  | _ => false

/-- The instruction ended as usual, in 64-bit code. -/
@[inline] def usual (system : SystemRegs) (r : Regs) : Bool :=
  same r.system system && nothingPending r.hidden
    && (r.cs.codeSize = .code64 && r.rip.toNat < 2 ^ 47)

structure Result (σ : Type) where
  state : σ
  memo : DecodeCache setup
  /-- The number of instructions not run. -/
  left : Nat

def runInstructions (cpu : CpuModel) (system : SystemRegs) (v : View space)
    (memo : DecodeCache setup) (seed : UInt64) : (fuel : Nat) → Result setup (View space)
  | 0 => ⟨v, memo, 0⟩
  | fuel + 1 =>
    match serve setup.takes v.saved v.ram v.tlb seed v.rest with
    | ⟨saved, .ret r, ram, tlb⟩ =>
      if usual system r && fuel != 0 then
        tlb.address ram .execute r.rip.toNat fun (tlb, ram, found) =>
          let a := found.getD 0
          let fits := fun d : Decoded setup =>
            found.isSome && r.rip.toNat % 4096 + d.length ≤ 4096 && holds ram a d.bytes
          match (memo.getD (a % 2 ^ 20) none).filter fits with
          | some d =>
            let rest := afterFetch cpu r d.instr (.ofNat 64 d.length)
            runInstructions cpu system ⟨r, rest, ram, tlb⟩ memo (splitmix64 seed) fuel
          | none =>
            let memo := memo.add setup ram a
            runInstructions cpu system ⟨r, instructionCycle.run cpu r, ram, tlb⟩ memo
              (splitmix64 seed) fuel
      else ⟨⟨saved, .ret r, ram, tlb⟩, memo, fuel⟩
    | v => ⟨v, memo, fuel + 1⟩

/-- The addresses of `size` bytes from `la`, found page by page and put before `rest`. -/
def locate (space : AddressSpace) (kind : AccessKind) (la size : Nat) (rest : Loc) : Option Loc :=
  if size = 0 then some rest else
    let part := min size ((la + size - 1) % 4096 + 1)
    match space.lookup kind (la + size - part) with
    | some a => locate space kind la (size - part) (List.range' a part ++ rest)
    | none => none
termination_by size
decreasing_by omega

def located (x : Buffer) (space : AddressSpace) : Option Loc :=
  locate space x.kind x.start.toNat x.size []

/-- The host acts on it before the next step. -/
def needsHost : Event interface → Bool
  | .notice _ (.sigaction number _) => number == SIGCHLD
  | .notice _ what => (what matches
    .mapped _ | .mappingsWritable _ | .growing .. | .started .. | .forked _ (some _) _)
  | _ => false

/-- The steps in the kernel that pin, read or store whole buffers, and changes of state between
them, unless the host must act first. -/
def transfer (s : RunState κ) (i : Nat) (pins : Pins) :
    KernelProg interface κ UserRegs → RunState κ
  | .ask (.pinRead buffer) k =>
    let kernel := s.seen setup.kernel i
    match located buffer (setup.kernel.reach kernel) with
    | some loc =>
      let pins := { pins with held := ⟨buffer, loc, false⟩ :: pins.held }
      transfer { s with kernel } i pins (k (s.ram.bytes loc))
    | none => s.set i (.inKernel pins (.ask (.pinRead buffer) k))
  | .ask (.pin buffer) k =>
    let kernel := s.seen setup.kernel i
    match located buffer (setup.kernel.reach kernel) with
    | some loc =>
      transfer { s with kernel } i { pins with held := ⟨buffer, loc, false⟩ :: pins.held } (k ())
    | none => s.set i (.inKernel pins (.ask (.pin buffer) k))
  | .ask (.pinLoose buffer) k =>
    let kernel := s.seen setup.kernel i
    match located buffer (setup.kernel.reach kernel) with
    | some loc =>
      let pins := { pins with
        held := ⟨buffer, loc, true⟩ :: pins.held
        contested := pins.contested.filter (!loc.contains ·) }
      transfer { s with kernel } i pins
        (k (if buffer.kind == .read then s.ram.bytes loc else []))
    | none => s.set i (.inKernel pins (.ask (.pinLoose buffer) k))
  | .ask (.store a bytes) k =>
    let kernel := s.seen setup.kernel i
    match located (.forStore a bytes) (setup.kernel.reach kernel) with
    | some loc => transfer { s with kernel, ram := s.ram.place loc bytes } i pins (k ())
    | none => s.set i (.inKernel pins (.ask (.store a bytes) k))
  | .ask (.getModify f) k =>
    if !s.lastEvent.any needsHost && !pins.held.isEmpty then
      let kernel := s.seen setup.kernel i
      transfer { s with kernel := f kernel } i pins (k kernel)
    else s.set i (.inKernel pins (.ask (.getModify f) k))
  | rest => s.set i (.inKernel pins rest)

/-- Up to `fuel` instructions of thread `i`. -/
def runFast (s : RunState κ) (i : Nat) (memo : DecodeCache setup) (seed : UInt64) (fuel : Nat) :
    Result setup (RunState κ) :=
  if !s.clean i then ⟨s, memo, fuel⟩ else
  match s.threads.get i with
  | .running saved false rest =>
    let space := setup.kernel.space (s.seen setup.kernel i)
    let tlb : Tlb space := .replicate 256 ⟨0, space.get 0, rfl⟩
    let system := setup.system (setup.kernel.hasTiles (s.seen setup.kernel i) i)
    let ⟨ram, threads, kernel, queue, copies, last, status⟩ := s
    let y :=
      runInstructions setup (setup.host.cfg.cpu 0) system ⟨saved, rest, ram, tlb⟩ memo seed fuel
    let threads := threads.set i (.running y.state.saved false y.state.rest)
    ⟨⟨y.state.ram, threads, kernel, queue, copies, last, status⟩, y.memo, y.left⟩
  | .inKernel pins rest => ⟨transfer setup s i pins rest, memo, fuel⟩
  | _ => ⟨s, memo, fuel⟩

end X86.User.Runner
