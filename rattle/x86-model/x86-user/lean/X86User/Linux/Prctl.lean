-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.External.Special
public import X86User.Linux.Seccomp
public import X86User.Linux.Signal.Calls

/-! `prctl` and `arch_prctl`: settings of a thread or process, chosen by a number. -/

@[expose] public section
namespace X86.User.Linux

/-- Options of `prctl` that Linux does not have on x86. -/
def foreignOption (option : Nat) : Bool :=
  foreignPrctls.contains option
    || (PR_FUTEX_HASH <ᵇ option && ![PR_GET_AUXV, PR_SET_VMA, PR_SET_PTRACER].contains option)

def getTidAddress (i : Nat) (a : U64) : M Unit := do
  failIf (← chance .featureMissing) EINVAL
  copyToUser a ((← get).task i).clearChildTid.toBytes

/-- Success is undefined unless the option is past `PR_SET_MM_BRK` and the address is in the main
stack, as the manual pages ask, above what it gained. -/
def prctlSetMm (option page : Nat) (world : M U64) : M U64 := do
  let result ← world
  let x ← getMm
  demand (PR_SET_MM_BRK <ᵇ option && x.isStack page && x.initialFrames.contains (x.frame page))
  pure result

/-- The world gives only the size. Zeros follow the vector. -/
def getAuxv (a size : U64) (world : M U64) : M U64 := do
  let result ← world
  let bytes := (← get).savedAuxv.flatMap fun y => y.1.toBytes ++ y.2.toBytes
  copyToUser a ((List.range (min result.toNat size.toNat)).map (bytes.getD · 0#8))
  pure result

/-- A name may split mappings, and the stack also once it has grown to these bytes. -/
def noteName (a size : U64) : M Unit :=
  modifyMm fun x =>
    let y := noteChange .prctl (.of a size) x
    if (PageRange.of a size).stop ≤ᵇ x.stackFloor then y
    else { y with stack.seam := min x.stack.seam (pageOf a) }

def prctl (i option : Nat) (a b c : U64) (world : M U64) : M U64 := do
  failIf (foreignOption option) EINVAL
  -- The row sees only 32 bits of the second argument, so it must fit.
  demand (option != PR_SET_SPECULATION_CTRL || a == Param.int.truncate a)
  demand (option != PR_SET_MM || a.field 0 32 <ᵇ PR_SET_MM_AUXV)
  when (option == PR_SET_VMA) (noteName b c)
  if option == PR_GET_AUXV then getAuxv a b world
  else if option == PR_GET_TID_ADDRESS then returnZero (getTidAddress i a)
  else if option == PR_SET_MM then prctlSetMm (a.field 0 32) (pageOf b) world
  else if option == PR_SET_VMA then ensuring world (noteName b c)
  else if option == PR_SET_SECCOMP then prctlSeccomp i a b else world

/-! ## `arch_prctl` -/

def State.altStacksHold (x : State) (least : U64) (ended : Bool) : Bool :=
  (x.tasks.map (·.altStack.size) ++ if ended then x.lastStacks else []).all fun size =>
    size == 0#64 || least.ule size

/-- Ask for permission to use AMX tile data. Each alternate signal stack must have `AT_MINSIGSTKSZ`
bytes, perhaps even that of a thread that has ended. Later ones must exceed that, less the marker
that ends a frame and, if Linux is built for 32-bit programs, their header. A `fork` must not be
under way, as Linux copies the permission later than the pages. -/
def requestTiles (feature : U64) : M Unit := do
  when (feature != XFEATURE_XTILE_DATA) (failAmong EOPNOTSUPP [EINVAL])
  failIf (!has (← get).boot.xfeatures tileDataOnly) EOPNOTSUPP
  let least ← orUnmodelled ((← get).savedAuxv.lookup AT_MINSIGSTKSZ)
  let header := if ← chance .featureMissing then 0#64 else fregsBytes
  let later := least - FP_XSTATE_MAGIC2_SIZE - header
  let ended ← chance .zombieFound
  let x ← getModifyState fun y =>
    if y.altStacksHold least ended then { y with tileGrant := y.tileGrant.or (some later) } else y
  when x.tileGrant.isNone do
    failIf (!x.altStacksHold least ended) ENOSPC
    demand (!x.forking)

/-- Questions answered in the word at `a`. Shadow stacks are off, if Linux knows of them. Other
codes in `archPrctlGroups` are undefined. -/
def archPrctlGet (u : UserRegs) (code : Nat) (a : U64) : M Unit := do
  if !archPrctlGroups.contains (code / 0x1000) then fail EINVAL
  else if code == ARCH_GET_FS then copyToUser a u.fs.base.toBytes
  else if code == ARCH_GET_GS then copyToUser a u.gs.base.toBytes
  else if code == ARCH_SHSTK_STATUS then
    failIf (← chance .featureMissing) EINVAL
    copyToUser a (Bits.toBytes 0#64)
  else
    demand (code == ARCH_GET_XCOMP_SUPP || code == ARCH_GET_XCOMP_PERM)
    let x ← get
    let barred := flagIf (code == ARCH_GET_XCOMP_PERM && x.tileGrant.isNone) tileDataOnly
    let all := x.boot.xfeatures
    let mask ← (if all == 0#64 then anyBits 64 else pure (all &&& ~~~barred))
    copyToUser a mask.toBytes

def archPrctl (i : Nat) (u : UserRegs) (code : Nat) (a : U64) : M UserRegs := do
  if code == ARCH_SET_FS then
    demandUserAddress a
    syscallReturn i { u with fs.base := a } 0#64
  else if code == ARCH_SET_GS then
    demandUserAddress a
    syscallReturn i { u with gs.base := a } 0#64
  else if code == ARCH_REQ_XCOMP_PERM then
    syscallReturn i u (← toWord (returnZero (requestTiles a)))
  else syscallReturn i u (← toWord (returnZero (archPrctlGet u code a)))

end X86.User.Linux
