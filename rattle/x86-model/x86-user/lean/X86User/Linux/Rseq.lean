-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Mm.Pages

/-! The area for restartable sequences. -/

@[expose] public section
namespace X86.User.Linux

/-- The part of the area that Linux uses. -/
abbrev rseqAreaBytes : Nat := 32

/-- The processor's number twice, then its node and the thread's concurrency number at byte 20. -/
def writeRseqArea (area : U64) (first second node own : Nat) : M Unit :=
  forM (fun x => store (area + x.1) (Bits.ofNat 32 x.2).toBytes)
    [(0#64, first), (4#64, second), (20#64, node), (24#64, own)]

/-- In an area over 32 bytes, later Linux checks the numbers and may clear bytes 28 to 31. -/
def isLongRseq (len : Bits 32) : Bool := rseqAreaBytes <ᵇ len.toNat

def noteLongRseq (i : Nat) (area : U64) (len : Bits 32) : M Unit :=
  when (isLongRseq len) do
    let left ← pinRead area rseqAreaBytes
    modifyState (updateTask i fun t => { t with rseqBytes := left })

/-- Linux first clears `rseq_cs` (bytes 8 to 15). It has at most 1024 nodes (`NODES_SHIFT`). -/
def updateRseqCpu (i : Nat) (x : State) (area : U64) (len : Bits 32) : M Unit := do
  let number ← choose (.cpu x.boot.maxCpu)
  let node ← choose (.upTo 1023)
  let own ← choose (.cpu x.boot.maxCpu)
  store (area + 8#64) (Bits.toBytes 0#64)
  writeRseqArea area number number node own
  noteLongRseq i area len

/-- A long area must be as Linux left it. In a short one, `rseq_cs` and the flags (bytes 8 to 19)
must be zero: no sequence is under way. Linux stores only zeros there, so other threads may read
them. -/
def pinRseqArea (i : Nat) (area : U64) (len : Bits 32) : M Unit := do
  pin area 8
  pin (area + 20#64) 8
  if isLongRseq len then demand ((← pinRead area rseqAreaBytes) == ((← get).task i).rseqBytes)
  else demand (Bits.ofBytes 96 (← pinRead (area + 8#64) 12) == 0#96)

/-- `rseq_cs` and the last four of the 32 bytes must be zero. Linux may set flags. -/
def pinNewLongRseq (area : U64) : M Unit := do
  pin area rseqAreaBytes
  let found ← pinRead area rseqAreaBytes
  demand (u64At found 8 == 0#64 && Bits.ofBytes 32 (found.drop 28) == 0#32)
  havoc (area + 16#64) 4

/-- Linux updates the area unless the thread stayed on its processor. -/
def refreshRseq (i : Nat) (x : State) : M Unit :=
  let t := x.task i
  when (t.rseq != 0#64) do
    pinRseqArea i t.rseq t.rseqLen
    when (!(← chance .notMigrated)) (updateRseqCpu i x t.rseq t.rseqLen)

/-- A thread registers one aligned area at a time, and withdraws it by the same arguments. -/
def KernelTask.rseqErrno (t : KernelTask) (area flags : U64) (len sig : Bits 32) : Option Errno :=
  let withdraws := has flags RSEQ_FLAG_UNREGISTER
  if flags.field 1 31 != 0 then some EINVAL
  else if t.rseq == 0#64 then
    if withdraws || area.field 0 5 != 0 || len.toNat <ᵇ rseqAreaBytes then some EINVAL else none
  else if t.rseq != area || t.rseqLen != len then some EINVAL
  else if t.rseqSig != sig then some EPERM
  else if withdraws then none else some EBUSY

/-- Later versions of Linux refuse long areas that are not aligned to 64 bytes, give the second
flag a meaning, and first mark the numbers as unset. -/
def rseq (i : Nat) (area size flags signature : U64) : M Unit := do
  let x ← get
  let len := size.slice 0 32
  let sig := signature.slice 0 32
  let kept := if has flags RSEQ_FLAG_UNREGISTER then 0#64 else area
  demand (!flags.bit 1)
  failIfSome ((x.task i).rseqErrno area flags len sig)
  when (isLongRseq len && Bits.bit kept 5) (mayFail (fail EINVAL))
  demand (area != 0#64 && area.toNat + size.field 0 32 ≤ᵇ x.userEnd)
  (if isLongRseq len && kept != 0#64 then pinNewLongRseq area else pinRseqArea i area len)
  modifyState (updateTask i fun t => { t with rseq := kept, rseqLen := len, rseqSig := sig })
  if kept == 0#64 then writeRseqArea area 0 RSEQ_CPU_ID_UNINITIALIZED 0 0
  else
    when (!(← chance .featureMissing))
      (writeRseqArea area RSEQ_CPU_ID_UNINITIALIZED RSEQ_CPU_ID_UNINITIALIZED 0 0)
    noteLongRseq i area len

end X86.User.Linux
