-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.Mm.Touch

/-! Calls about where pages are kept: `mbind`, locking and `mincore`. -/

@[expose] public section
namespace X86.User.Linux

variable (A : Allocator) (cause : SyscallArgs)

/-- Advice on where to place pages. -/
def mbind (a size nodes : U64) (nodeBytes : Nat) : M Unit := do
  when (nodes != 0#64) (void (pinRead nodes nodeBytes))
  when (misaligned a) (failAmong EINVAL [EPERM])
  let x ← get
  demand (x.inSpace (.of a size) && x.anonymous (.of a size))
  askAllocator A cause (.of a size) ENOMEM [EPERM, EIO, EFAULT, EINVAL]

def setHomeNode (a size : U64) : M Unit := do
  failIf (misaligned a) EINVAL
  let x ← get
  demand (x.inSpace (.of a size) && x.anonymous (.of a size))
  modifyOrFail A cause (.of a size) [ENOENT, EINVAL, EOPNOTSUPP] fun x => x

/-- A failure may leave pages locked. -/
def mlock (a size : U64) (onFault : Bool) : M Unit := do
  let p := PageRange.around a size.toNat
  demand ((← get).inSpace p)
  modifyMm (setLocked p true)
  demandCopiesStay p
  askAllocator A cause p ENOMEM [EPERM, EAGAIN]
  when (!onFault) (faultIn A p)

/-- The size must not wrap as it is rounded up. -/
def munlock (a size : U64) : M Unit := do
  let p := PageRange.around a size.toNat
  demand (p.count * pageBytes <ᵇ 2 ^ 64)
  modifyOrFail A cause p [EINVAL] (setLocked p false)

/-- It changes no rights and splits nothing. The pages it brings in are not counted, so the
allocator must not be `demandPaged`. -/
def mlockall (flags : U64) : M Unit := do
  failIf (!has flags (MCL_CURRENT ||| MCL_FUTURE)
    || !hasFlags flags 0#64 (MCL_CURRENT ||| MCL_FUTURE ||| MCL_ONFAULT)) EINVAL
  demand (!A.demandPaged)
  modifyOrFail A cause nowhere [EPERM] fun x =>
    { x with
      locked := if has flags MCL_CURRENT then .const true else x.locked
      locksNew := has flags MCL_FUTURE }
  when (has flags MCL_CURRENT) (demandCopiesStay everywhere)

def munlockall : M Unit :=
  modifyMm fun x =>
    { noteChange .munlockall nowhere x with locked := .const false, locksNew := false }

def residency : M Byte := do return Bits.ofBool 8 (!(← chance .notResident))

/-- One byte for each page. -/
def mincore (a size bytes : U64) : M Unit := do
  let p := PageRange.of a size
  failIf (misaligned a) EINVAL
  failIf ((← get).userEnd <ᵇ a.toNat + size.toNat) ENOMEM
  pin bytes p.count
  onFail (askAndVisit A cause EAGAIN [EFAULT] p) fun _ => havoc bytes p.count
  storeEach residency bytes p.count

end X86.User.Linux
