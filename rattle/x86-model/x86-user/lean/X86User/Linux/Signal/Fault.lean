-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Return

/-! Faults that become signals. -/

@[expose] public section
namespace X86.User.Linux

/-- The frame shows the vector, and an error code of zero unless `more` has another. -/
def signalFault (i : Nat) (u : UserRegs) (vector : Byte) (more : List (Nat × U64))
    (signo : Signo) (code : Bits 32) (address : U64) : M UserRegs := do
  let words := (Sigframe.trapno, vector.zext 64) :: (Sigframe.err, 0#64) :: more
  let trap := words.map fun x => (x.1, x.2.toBytes)
  modifyState (forceSignal i signo code (address.zext 256))
  deliver i trap fun _ => u

/-- A guard may count as mapped or not. The error code shows the access, and may also show a present
page (bit 0), a reserved bit (3) or a protection key (5). -/
def signalPageFault (i : Nat) (u : UserRegs) (la : U64) (kind : AccessKind) (x : MmState) :
    M UserRegs := do
  let access := Bits.ofFlags 64 [(2, true), (1, kind == .write), (4, kind == .execute)]
  let reason := access ||| ((← choose (.faultCode la)) &&& 0x29#64)
  let page := pageOf la
  let counts ← chance .countsAsMapped
  let mapped := (x.pages.get page).any fun m => m.state != .guard || counts
  let signal := signalFault i u 14#8 [(Sigframe.err, reason), (Sigframe.cr2, la)]
  if x.pastEof kind page then signal SIGBUS BUS_ADRERR la
  else signal SIGSEGV (if mapped then SEGV_ACCERR else SEGV_MAPERR) la

/-- A trap clears the resume flag, and #GP may. -/
def clearResume (u : UserRegs) : UserRegs :=
  { u with systemFlags.rf := false }

/-- INT3 has one byte, and INT 3 two. -/
def breakpoint (i : Nat) (u : UserRegs) : M UserRegs := do
  let size := if (← pinRead u.rip 1) == [0xCD#8] then 2 else 1
  demand ([[0xCC#8], [0xCD#8, 3#8]].contains (← pinRead u.rip size))
  signalFault i { clearResume u with rip := u.rip + Bits.ofNat 64 size } 3#8 [] SIGTRAP SI_KERNEL
    0#64

/-- The first exception that is raised and not masked. With none, the fault is ignored. -/
def floatFault (i : Nat) (u : UserRegs) (e : Exception) (raised masked : FloatExceptions) :
    M UserRegs :=
  let codes := [(FloatException.invalid, FPE_FLTINV), (.zeroDivide, FPE_FLTDIV),
    (.overflow, FPE_FLTOVF), (.denormal, FPE_FLTUND), (.underflow, FPE_FLTUND),
    (.inexact, FPE_FLTRES)]
  match codes.find? fun x => raised.get x.1 && !masked.get x.1 with
  | none => exitToUser i u
  | some x => signalFault i u e.vector [] SIGFPE x.2 u.rip

/-- With permission, the thread gets tile data and the instruction starts again. -/
def tileFault (i : Nat) (u : UserRegs) : M UserRegs := do
  if (← get).tileGrant.isSome then
    modifyState (updateTask i fun t => { t with hasTiles := true })
    exitToUser i u
  else
    modifyState (forceSignal i SIGILL ILL_ILLOPC (u.rip.zext 256))
    deliverSignal i u

/-- Undefined if Linux may emulate the instruction (UMIP: opcode 0F 00 or 0F 01, also after a prefix
of Xen or KVM, which starts with 0F 0B) or skip it (CLI and STI, with I/O privilege). -/
def demandNotEmulated (rip : U64) : M Unit := do
  let space := (← get).space
  let size := fun kind => (((Buffer.mk rip 15 kind).addresses space).takeWhile Option.isSome).length
  let isPrefix := fun (b : Byte) => b.field 4 4 == 4
    || [0x26, 0x2E, 0x36, 0x3E, 0x64, 0x65, 0x66, 0x67, 0xF0, 0xF2, 0xF3].contains b.toNat
  let opcode := u64At ((← pinRead rip (max (size .read) (size .execute))).dropWhile isPrefix) 0
  demand (![0x000F, 0x010F, 0x0B0F].contains (opcode.field 0 16)
    && ![0xFA, 0xFB].contains (opcode.field 0 8))

end X86.User.Linux
